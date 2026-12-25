import Ix.Cert.ProgramBridge.DynMemsegRounds
import Ix.Cert.ProgramBridge.DynMemsegCliqueW
import Ix.Cert.ProgramBridge.DynMemsegMultiRow

set_option autoImplicit false

/-! # Tier B + Tier C Kernel-Checked Certificates for Dynamic-Channel `MEMSEG` Circuits

Unifies all three tiers into a single `O(1)`-lookup `Radix16`-indexed kernel certificate
`keyCircuitHasForbiddenMemseg_false_of_dynWitBC`:

1. **Derived facts (`DynMemsegRounds`):** up to `128` parallel fixpoint rounds over `facts : Radix16 DFact`.
2. **Pre-verified `Radix16` tables (each entry checked once per circuit):**
   - `sumsR`: positive boolean sums `S` (`ba.varPosSums`),
   - `upsR`: dominance pairs `(u, a)` (`a = u ∨ a ∈ ba.varLe[u]`),
   - `ancsR`: ancestor pairs `(u, A)` (`aid ∈ ba.varAnc[u]` with `ba.affs[aid]! = A`),
   - `adjsR`: symmetric base-pair / `exclusive_zero` `disjAdj` entries.
3. **Per-lookup witnesses:**
   - All three `varsDisjoint` routes (`sum`, `ups`, `anc`/`ancExcl`),
   - Signed negative-term nonnegativity (`posOnly`, `buckets`, `sumAnc`) with sharded `MultiRowsOk`,
   - Sum bound or weighted outlier clique bound (`tight_bound_weighted`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert
open AdmissionSpec
open AdmissionSpec.BoolAnalysis

/-! ## Indexed `leEdges` Paths -/

/-- One indexed edge along `ba.leEdges`: either a derived `.le a b` or a `.zwo s c` edge. -/
inductive IdxStep where
  | le (factIdx : Nat)
  | zwo (zwoIdx bsIdx bcIdx : Nat)

/-- Verify a path of `IdxStep`s from affine `a` to affine `e` using only fact indices `< lim`. -/
def checkIdxPath (facts : Radix16 DFact) (lim : Nat) : Affine → List IdxStep → Affine → Bool
  | a, [], e => a == e
  | a, .le fi :: ws, e =>
    decide (fi < lim) &&
    match facts.get fi with
    | some (.le a' b) => a' == a && checkIdxPath facts lim b ws e
    | _ => false
  | a, .zwo zi si ci :: ws, e =>
    decide (zi < lim) && decide (si < lim) && decide (ci < lim) &&
    match facts.get zi, facts.get si, facts.get ci with
    | some (.zwo s c), some (.bool bs), some (.bool bc) =>
      c != s && bs == Affine.mainCur s && bc == Affine.mainCur c &&
        a == Affine.mainCur c && checkIdxPath facts lim (Affine.mainCur s) ws e
    | _, _, _ => false

theorem checkIdxPath_reach {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo) :
    ∀ (ws : List IdxStep) (a e : Affine), checkIdxPath facts lim a ws e = true →
      ∀ ai, st.internMap[a]? = some ai → ∃ ei, st.internMap[e]? = some ei ∧ LeReach ba.leEdges ai ei
  | [], a, e, hp, ai, hai => by
    simp only [checkIdxPath, beq_iff_eq] at hp
    subst hp
    exact ⟨ai, hai, LeReach.refl ai⟩
  | .le fi :: ws, a, e, hp, ai, hai => by
    unfold checkIdxPath at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hfi, hm⟩ := hp
    cases hf : facts.get fi with
    | none => rw [hf] at hm; cases hm
    | some f =>
      rw [hf] at hm; cases f with
      | le a' b =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨rfl, hrest⟩ := hm
        obtain ⟨ai', bi, ha, hb, hle⟩ := hK fi hfi _ hf
        rw [hai] at ha; cases ha
        obtain ⟨ei, he, hr⟩ := checkIdxPath_reach hF hK ws b e hrest bi hb
        exact ⟨ei, he, LeReach.cons (hF.leVec.edge _ _ hle) hr⟩
      | _ => cases hm
  | .zwo zi si ci :: ws, a, e, hp, ai, hai => by
    unfold checkIdxPath at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hzi, hsi⟩, hci⟩, hm⟩ := hp
    cases hfz : facts.get zi with
    | none => rw [hfz] at hm; cases hm
    | some fz =>
      rw [hfz] at hm; cases fz with
      | zwo s c =>
        cases hfs : facts.get si with
        | none => rw [hfs] at hm; cases hm
        | some fs =>
          rw [hfs] at hm; cases fs with
          | bool bs =>
            cases hfc : facts.get ci with
            | none => rw [hfc] at hm; cases hm
            | some fc =>
              rw [hfc] at hm; cases fc with
              | bool bc =>
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hm
                obtain ⟨⟨⟨⟨hcs, rfl⟩, rfl⟩, rfl⟩, hrest⟩ := hm
                obtain ⟨sid, hsid, hsb⟩ := hK si hsi _ hfs
                obtain ⟨cid, hcid, hcb⟩ := hK ci hci _ hfc
                rw [hai] at hcid; cases hcid
                obtain ⟨ei, he, hr⟩ := checkIdxPath_reach hF hK ws (Affine.mainCur s) e hrest sid hsid
                exact ⟨ei, he, LeReach.cons (hF.leVec.zedge s c sid ai (hK zi hzi _ hfz) hcs hsid hsb hai hcb) hr⟩
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm

/-! ## Pre-Verified `Radix16` Tables (`sumsR`, `upsR`, `ancsR`, `adjsR`) -/

/-- Check that every term `(k, coeff)` of a sum has `k % 2 = 0`, `coeff = 1`, and a boolean fact
index `< lim` in `facts`. -/
def checkSumTerms (facts : Radix16 DFact) (lim : Nat) : List (Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (k, c) :: ts, bi :: bs =>
    k % 2 == 0 && c == 1 && decide (bi < lim) &&
      (facts.get bi == some (.bool (Affine.mainCur (k / 2)))) && checkSumTerms facts lim ts bs
  | _, _ => false

theorem checkSumTerms_sound {st : BuildState} {le zwo : LeMap} {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo) :
    ∀ (ts : List (Nat × Nat)) (bs : List Nat), checkSumTerms facts lim ts bs = true →
      ∀ t ∈ ts, t.1 % 2 = 0 ∧ t.2 = 1 ∧ StHasBool st (Affine.mainCur (t.1 / 2))
  | [], [], _, _, ht => by cases ht
  | [], _ :: _, hc, _, _ => by simp [checkSumTerms] at hc
  | _ :: _, [], hc, _, _ => by simp [checkSumTerms] at hc
  | (k, c) :: ts, bi :: bs, hc, t, ht => by
    simp only [checkSumTerms, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hk, hc1⟩, hbi⟩, hf⟩, hrest⟩ := hc
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact ⟨hk, hc1, hK bi hbi _ hf⟩
    · exact checkSumTerms_sound hK ts bs hrest t hmem

/-- Check one positive boolean sum table entry `sumsR.get idx = some S`. -/
def checkSumSpec (facts : Radix16 DFact) (lim : Nat) (sumsR : Radix16 Affine)
    (idx : Nat) (spec : Nat × List Nat) : Bool :=
  let (sfIdx, tbIdxs) := spec
  decide (sfIdx < lim) &&
  match sumsR.get idx, facts.get sfIdx with
  | some S, some (.bool S') =>
    S == S' && S.c == 0 && decide (2 ≤ S.terms.size) && checkSumTerms facts lim S.terms.toList tbIdxs
  | _, _ => false

def checkSumList (facts : Radix16 DFact) (lim : Nat) (sumsR : Radix16 Affine) :
    Nat → List (Nat × List Nat) → Bool
  | _, [] => true
  | idx, s :: rest => checkSumSpec facts lim sumsR idx s && checkSumList facts lim sumsR (idx + 1) rest

/-- Semantics of a verified `sumsR` entry `S`: every `(2*u, 1)` term puts `id(S)` into `varPosSums[u]`. -/
def SumEntryOk (st : BuildState) (ba : BoolAnalysis) (S : Affine) : Prop :=
  ∃ id, st.internMap[S]? = some id ∧
    ∀ u, (2 * u, 1) ∈ S.terms.toList →
      ∃ arr, ba.varPosSums[u]? = some arr ∧ arr.toList.Pairwise (· < ·) ∧ id ∈ arr.toList

theorem checkSumSpec_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hg : Good st le zwo) (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    {sumsR : Radix16 Affine} {idx : Nat} {spec : Nat × List Nat}
    (hc : checkSumSpec facts lim sumsR idx spec = true) :
    ∀ S, sumsR.get idx = some S → SumEntryOk st ba S := by
  intro S hS
  obtain ⟨sfIdx, tbIdxs⟩ := spec
  unfold checkSumSpec at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hsf, hm⟩ := hc
  rw [hS] at hm
  cases hf : facts.get sfIdx with
  | none => rw [hf] at hm; cases hm
  | some f =>
    rw [hf] at hm; cases f with
    | bool S' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      obtain ⟨⟨⟨rfl, hsc⟩, hsz⟩, hts⟩ := hm
      obtain ⟨id, hid, hib⟩ := hK sfIdx hsf _ hf
      have hsound := hg.bs.intern_sound _ _ hid
      have hterms := checkSumTerms_sound hK S.terms.toList tbIdxs hts
      refine ⟨id, hid, fun u hu => ?_⟩
      obtain ⟨arr, harr, hsort, hmem⟩ := hF.varPosSums id hib (by rw [hsound.2]; exact hsc)
        (by rw [hsound.2]; exact hsz) (fun x hx => hterms x (hsound.2 ▸ hx))
        (2 * u, 1) (by rw [hsound.2]; exact hu)
      have hdiv : 2 * u / 2 = u := by omega
      rw [hdiv] at harr
      exact ⟨arr, harr, hsort, hmem⟩
    | _ => cases hm

theorem checkSumList_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hg : Good st le zwo) (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    (sumsR : Radix16 Affine) :
    ∀ (base : Nat) (specs : List (Nat × List Nat)),
      checkSumList facts lim sumsR base specs = true →
      ∀ idx, base ≤ idx → idx < base + specs.length → ∀ S, sumsR.get idx = some S → SumEntryOk st ba S
  | _, [], _, _, hlo, hhi, _, _ => by simp at hhi; omega
  | base, s :: rest, hc, idx, hlo, hhi, S, hS => by
    simp only [checkSumList, Bool.and_eq_true] at hc
    by_cases heq : idx = base
    · subst heq; exact checkSumSpec_sound hg hF hK hc.1 S hS
    · exact checkSumList_sound hg hF hK sumsR (base + 1) rest hc.2 idx (by omega) (by simp at hhi; omega) S hS

/-- Justification of a dominance entry `upsR.get idx = some (u, a)` (`a = u ∨ a ∈ varLe[u]`). -/
inductive UpSpec where
  | self
  | zwo (zwoIdx baIdx buIdx : Nat)
  | path (buIdx : Nat) (steps : List IdxStep)

def checkUpSpec (facts : Radix16 DFact) (lim : Nat) (upsR : Radix16 (Nat × Nat))
    (idx : Nat) : UpSpec → Bool
  | .self =>
    match upsR.get idx with
    | some (u, a) => u == a
    | none => false
  | .zwo zi bi ui =>
    decide (zi < lim) && decide (bi < lim) && decide (ui < lim) &&
    match upsR.get idx, facts.get zi, facts.get bi, facts.get ui with
    | some (u, a), some (.zwo a' u'), some (.bool baA), some (.bool buA) =>
      a' == a && u' == u && baA == Affine.mainCur a && buA == Affine.mainCur u
    | _, _, _, _ => false
  | .path ui steps =>
    decide (ui < lim) &&
    match upsR.get idx, facts.get ui with
    | some (u, a), some (.bool buA) =>
      a != u && buA == Affine.mainCur u && checkIdxPath facts lim (Affine.mainCur u) steps (Affine.mainCur a)
    | _, _ => false

def checkUpList (facts : Radix16 DFact) (lim : Nat) (upsR : Radix16 (Nat × Nat)) :
    Nat → List UpSpec → Bool
  | _, [] => true
  | idx, s :: rest => checkUpSpec facts lim upsR idx s && checkUpList facts lim upsR (idx + 1) rest

theorem checkUpSpec_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hg : Good st le zwo) (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    {upsR : Radix16 (Nat × Nat)} {idx : Nat} {spec : UpSpec}
    (hc : checkUpSpec facts lim upsR idx spec = true) :
    ∀ u a, upsR.get idx = some (u, a) → a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true := by
  intro u a hua
  cases spec with
  | self =>
    unfold checkUpSpec at hc; dsimp only at hc; rw [hua] at hc
    simp only [beq_iff_eq] at hc; exact Or.inl hc.symm
  | zwo zi bi ui =>
    unfold checkUpSpec at hc; dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hzi, hbi⟩, hui⟩, hm⟩ := hc
    rw [hua] at hm
    cases hfz : facts.get zi with
    | none => rw [hfz] at hm; cases hm
    | some fz =>
      rw [hfz] at hm; cases fz with
      | zwo a' u' =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool baA =>
            cases hfu : facts.get ui with
            | none => rw [hfu] at hm; cases hm
            | some fu =>
              rw [hfu] at hm; cases fu with
              | bool buA =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hm
                obtain ⟨⟨⟨ha', hu'⟩, hba⟩, hbu⟩ := hm
                subst ha' hu' hba hbu
                exact Or.inr (hF.varLeZwo a' u' (hK zi hzi _ hfz) (hK bi hbi _ hfb) (hK ui hui _ hfu))
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | path ui steps =>
    unfold checkUpSpec at hc; dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hui, hm⟩ := hc
    rw [hua] at hm
    cases hfu : facts.get ui with
    | none => rw [hfu] at hm; cases hm
    | some fu =>
      rw [hfu] at hm; cases fu with
      | bool buA =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hm
        obtain ⟨⟨hau, rfl⟩, hp⟩ := hm
        have hbu := hK ui hui _ hfu
        obtain ⟨uid, huid, _⟩ := id hbu
        obtain ⟨aid, haid, hreach⟩ := checkIdxPath_reach hF hK steps _ _ hp uid huid
        have hmem := bfsAncestors_complete _ _ hF.leVec.bd uid (hg.bs.intern_sound _ _ huid).1 aid hreach
        exact Or.inr (hF.varLeAnc u uid aid a hbu huid hmem (hg.bs.intern_sound _ _ haid).2 hau)
      | _ => cases hm

theorem checkUpList_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hg : Good st le zwo) (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    (upsR : Radix16 (Nat × Nat)) :
    ∀ (base : Nat) (specs : List UpSpec),
      checkUpList facts lim upsR base specs = true →
      ∀ idx, base ≤ idx → idx < base + specs.length →
        ∀ u a, upsR.get idx = some (u, a) → a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true
  | _, [], _, _, hlo, hhi, _, _, _ => by simp at hhi; omega
  | base, s :: rest, hc, idx, hlo, hhi, u, a, hua => by
    simp only [checkUpList, Bool.and_eq_true] at hc
    by_cases heq : idx = base
    · subst heq; exact checkUpSpec_sound hg hF hK hc.1 u a hua
    · exact checkUpList_sound hg hF hK upsR (base + 1) rest hc.2 idx (by omega) (by simp at hhi; omega) u a hua

/-- Check one ancestor table entry `ancsR.get idx = some (u, A)` via an indexed path. -/
def checkAncSpec (facts : Radix16 DFact) (lim : Nat) (ancsR : Radix16 (Nat × Affine))
    (idx : Nat) (spec : Nat × List IdxStep) : Bool :=
  let (buIdx, steps) := spec
  decide (buIdx < lim) &&
  match ancsR.get idx, facts.get buIdx with
  | some (u, A), some (.bool buA) =>
    buA == Affine.mainCur u && checkIdxPath facts lim (Affine.mainCur u) steps A
  | _, _ => false

def checkAncList (facts : Radix16 DFact) (lim : Nat) (ancsR : Radix16 (Nat × Affine)) :
    Nat → List (Nat × List IdxStep) → Bool
  | _, [] => true
  | idx, s :: rest => checkAncSpec facts lim ancsR idx s && checkAncList facts lim ancsR (idx + 1) rest

/-- Semantics of a verified `ancsR` entry `(u, A)`. -/
def AncEntryOk (ba : BoolAnalysis) (u : Nat) (A : Affine) : Prop :=
  ∃ anc aid, ba.varAnc[u]? = some anc ∧ aid ∈ anc.toList ∧ ba.affs[aid]! = A ∧ ba.internMap[A]? = some aid

theorem checkAncSpec_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hg : Good st le zwo) (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    {ancsR : Radix16 (Nat × Affine)} {idx : Nat} {spec : Nat × List IdxStep}
    (hc : checkAncSpec facts lim ancsR idx spec = true) :
    ∀ u A, ancsR.get idx = some (u, A) → AncEntryOk ba u A := by
  intro u A huA
  obtain ⟨buIdx, steps⟩ := spec
  unfold checkAncSpec at hc; dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hbu, hm⟩ := hc
  rw [huA] at hm
  cases hfu : facts.get buIdx with
  | none => rw [hfu] at hm; cases hm
  | some fu =>
    rw [hfu] at hm; cases fu with
    | bool buA =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hp⟩ := hm
      have hb := hK buIdx hbu _ hfu
      obtain ⟨uid, huid, _⟩ := id hb
      obtain ⟨aid, haid, hreach⟩ := checkIdxPath_reach hF hK steps _ A hp uid huid
      have hanc := hF.varAnc u uid hb huid
      have hmem := bfsAncestors_complete _ _ hF.leVec.bd uid (hg.bs.intern_sound _ _ huid).1 aid hreach
      refine ⟨_, aid, hanc, hmem, ?_, ?_⟩
      · rw [hF.affs]; exact (hg.bs.intern_sound _ _ haid).2
      · rw [hF.internMap]; exact haid
    | _ => cases hm

theorem checkAncList_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hg : Good st le zwo) (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    (ancsR : Radix16 (Nat × Affine)) :
    ∀ (base : Nat) (specs : List (Nat × List IdxStep)),
      checkAncList facts lim ancsR base specs = true →
      ∀ idx, base ≤ idx → idx < base + specs.length → ∀ u A, ancsR.get idx = some (u, A) → AncEntryOk ba u A
  | _, [], _, _, hlo, hhi, _, _, _ => by simp at hhi; omega
  | base, s :: rest, hc, idx, hlo, hhi, u, A, huA => by
    simp only [checkAncList, Bool.and_eq_true] at hc
    by_cases heq : idx = base
    · subst heq; exact checkAncSpec_sound hg hF hK hc.1 u A huA
    · exact checkAncList_sound hg hF hK ancsR (base + 1) rest hc.2 idx (by omega) (by simp at hhi; omega) u A huA

/-- Stored `disjAdj` table entry: either a direct symmetric pair `(A, some C, [])` or an
`exclusive_zero` star `(A, none, qcols)`. -/
abbrev AdjRec := Affine × Option Affine × List Nat

/-- Justification of an `adjsR` entry from a two-factor zero row. -/
inductive AdjSpec where
  | direct (zi : Nat) (swap : Bool) (pFactIdx qFactIdx : Nat)
  | excl (zi : Nat) (swap : Bool) (pFactIdx : Nat) (qBoolIdxs : List Nat)

def checkExclTerms (facts : Radix16 DFact) (lim fc : Nat) :
    List (Nat × Nat) → List Nat → List Nat → Bool
  | [], [], [] => true
  | (k, c) :: ts, bi :: bs, w :: ws =>
    k % 2 == 0 && c == fc && w == k / 2 && decide (bi < lim) &&
      (facts.get bi == some (.bool (Affine.mainCur (k / 2)))) && checkExclTerms facts lim fc ts bs ws
  | _, _, _ => false

theorem checkExclTerms_sound {st : BuildState} {le zwo : LeMap} {facts : Radix16 DFact} {lim fc : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo) :
    ∀ (ts : List (Nat × Nat)) (bs ws : List Nat), checkExclTerms facts lim fc ts bs ws = true →
      ws = ts.map (·.1 / 2) ∧
      ∀ t ∈ ts, t.1 % 2 = 0 ∧ t.2 = fc ∧ StHasBool st (Affine.mainCur (t.1 / 2))
  | [], [], [], _ => ⟨rfl, fun _ h => by cases h⟩
  | (k, c) :: ts, bi :: bs, w :: ws, hc => by
    simp only [checkExclTerms, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hk, hcf⟩, rfl⟩, hbi⟩, hf⟩, hrest⟩ := hc
    obtain ⟨hmap, htail⟩ := checkExclTerms_sound hK ts bs ws hrest
    refine ⟨by simp [hmap], fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact ⟨hk, hcf, hK bi hbi _ hf⟩
    · exact htail t hmem
  | [], _ :: _, _, hc => by simp [checkExclTerms] at hc
  | [], [], _ :: _, hc => by simp [checkExclTerms] at hc
  | _ :: _, [], _, hc => by simp [checkExclTerms] at hc
  | _ :: _, _ :: _, [], hc => by simp [checkExclTerms] at hc

def checkAdjSpec (nw : Radix16 NodeView) (aw : Radix16 (Option Affine)) (n : Nat)
    (zeros : Array Nat) (facts : Radix16 DFact) (lim : Nat) (adjsR : Radix16 AdjRec)
    (idx : Nat) : AdjSpec → Bool
  | .direct zi swap pi qi =>
    decide (pi < lim) && decide (qi < lim) &&
    match adjsR.get idx, zeros[zi]?, facts.get pi, facts.get qi with
    | some (A, some C, _), some z, some (.bool pB), some (.bool qB) =>
      match mulFactorsW nw aw n z 0 #[] (n + 1) with
      | some (0, fs) =>
        if fs.size == 2 && fs.all Affine.isCurOnly then
          let p := if swap then fs[1]! else fs[0]!
          let q := if swap then fs[0]! else fs[1]!
          p == A && q == C && p == pB && q == qB &&
            p.c == 0 && q.c == 0 && !p.terms.isEmpty && !q.terms.isEmpty
        else false
      | _ => false
    | _, _, _, _ => false
  | .excl zi swap pi qIdxs =>
    decide (pi < lim) &&
    match adjsR.get idx, zeros[zi]?, facts.get pi with
    | some (A, none, qcols), some z, some (.bool pB) =>
      match mulFactorsW nw aw n z 0 #[] (n + 1) with
      | some (0, fs) =>
        if fs.size == 2 && fs.all Affine.isCurOnly then
          let p := if swap then fs[1]! else fs[0]!
          let q := if swap then fs[0]! else fs[1]!
          p == A && p == pB && p.c == 0 && q.c == 0 && decide (2 ≤ q.terms.size) &&
            let fc := q.terms[0]!.2
            (fc == 1 || fc == GOLDILOCKS_P_MINUS_1) &&
              checkExclTerms facts lim fc q.terms.toList qIdxs qcols
        else false
      | _ => false
    | _, _, _ => false

def checkAdjList (nw : Radix16 NodeView) (aw : Radix16 (Option Affine)) (n : Nat)
    (zeros : Array Nat) (facts : Radix16 DFact) (lim : Nat) (adjsR : Radix16 AdjRec) :
    Nat → List AdjSpec → Bool
  | _, [] => true
  | idx, s :: rest =>
    checkAdjSpec nw aw n zeros facts lim adjsR idx s &&
      checkAdjList nw aw n zeros facts lim adjsR (idx + 1) rest

/-- Symmetric `disjAdj` predicate matching `build_varsDisjoint_anc`'s `hadj` requirement. -/
def DisjSym (ba : BoolAnalysis) (A C : Affine) : Prop :=
  (∀ sa tc, ba.internMap[A]? = some sa → ba.internMap[C]? = some tc →
    (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) ∧
  (∀ sa tc, ba.internMap[C]? = some sa → ba.internMap[A]? = some tc →
    (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList)

def AdjRecOk (ba : BoolAnalysis) : AdjRec → Prop
  | (A, some C, _) => DisjSym ba A C
  | (A, none, qcols) => ∀ w ∈ qcols, Affine.mainCur w ≠ A → DisjSym ba A (Affine.mainCur w)

private theorem zero_mem_of_getElem? {zeros : Array Nat} {zi z : Nat} (h : zeros[zi]? = some z) :
    z ∈ zeros.toList := by
  cases Nat.lt_or_ge zi zeros.size with
  | inl hlt =>
    have hzeq : zeros[zi] = z := by rw [Array.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
    rw [← hzeq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
  | inr hge => rw [Array.getElem?_eq_none hge] at h; cases h

theorem checkAdjSpec_sound {nodes : Array NodeView} {affs : Array (Option Affine)}
    {zeros : Array Nat} {nw : Radix16 NodeView} {aw : Radix16 (Option Affine)} {n : Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f →
      f.Holds (scanFixOut none (scanOut nodes zeros affs none)).1
        (scanFixOut none (scanOut nodes zeros affs none)).2.1
        (scanFixOut none (scanOut nodes zeros affs none)).2.2)
    {adjsR : Radix16 AdjRec} {idx : Nat} {spec : AdjSpec}
    (hc : checkAdjSpec nw aw n zeros facts lim adjsR idx spec = true) :
    ∀ rec, adjsR.get idx = some rec → AdjRecOk (BoolAnalysis.build nodes zeros affs) rec := by
  intro rec hrec
  cases spec with
  | direct zi swap pi qi =>
    unfold checkAdjSpec at hc; dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hpi, hqi⟩, hm⟩ := hc
    rw [hrec] at hm
    obtain ⟨A, cOpt, qcols⟩ := rec
    cases cOpt with
    | none => cases hm
    | some C =>
      cases hz : zeros[zi]? with
      | none => rw [hz] at hm; cases hm
      | some z =>
        rw [hz] at hm
        cases hfp : facts.get pi with
        | none => rw [hfp] at hm; cases hm
        | some fp =>
          rw [hfp] at hm; cases fp with
          | bool pB =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool qB =>
                dsimp only at hm
                cases hmf : mulFactorsW nw aw n z 0 #[] (n + 1) with
                | none => rw [hmf] at hm; cases hm
                | some pair =>
                  rw [hmf] at hm
                  obtain ⟨tc, fs⟩ := pair
                  cases tc with
                  | succ _ => cases hm
                  | zero =>
                    simp only at hm
                    split at hm
                    · rename_i hsc
                      simp only [beq_iff_eq] at hsc
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
                      obtain ⟨⟨⟨⟨⟨⟨⟨hpA, hqC⟩, hppB⟩, hqqB⟩, hpc⟩, hqc⟩, hpne⟩, hqne⟩ := hm
                      have hcm : collectMulFactorsExt nodes z affs = some (0, fs) := by
                        unfold collectMulFactorsExt; rw [hn]
                        exact mulFactorsW_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[] (0, fs) hmf
                      have hbp := hK pi hpi _ hfp
                      have hbq := hK qi hqi _ hfq
                      rw [← hppB] at hbp; rw [← hqqB] at hbq
                      have hres := build_disjAdj_direct (zero_mem_of_getElem? hz) hcm hsc.2 hsc.1
                        swap hpc hqc hpne hqne hbp hbq
                      simpa [AdjRecOk, DisjSym, hpA, hqC] using hres
                    · cases hm
              | _ => cases hm
          | _ => cases hm
  | excl zi swap pi qIdxs =>
    unfold checkAdjSpec at hc; dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hpi, hm⟩ := hc
    rw [hrec] at hm
    obtain ⟨A, cOpt, qcols⟩ := rec
    cases cOpt with
    | some _ => cases hm
    | none =>
      cases hz : zeros[zi]? with
      | none => rw [hz] at hm; cases hm
      | some z =>
        rw [hz] at hm
        cases hfp : facts.get pi with
        | none => rw [hfp] at hm; cases hm
        | some fp =>
          rw [hfp] at hm; cases fp with
          | bool pB =>
            dsimp only at hm
            cases hmf : mulFactorsW nw aw n z 0 #[] (n + 1) with
            | none => rw [hmf] at hm; cases hm
            | some pair =>
              rw [hmf] at hm
              obtain ⟨tc, fs⟩ := pair
              cases tc with
              | succ _ => cases hm
              | zero =>
                simp only at hm
                split at hm
                · rename_i hsc
                  simp only [beq_iff_eq] at hsc
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
                  obtain ⟨⟨⟨⟨⟨hpA, hppB⟩, hpc⟩, hqc⟩, hq2⟩, ⟨hfc, hex⟩⟩ := hm
                  have hcm : collectMulFactorsExt nodes z affs = some (0, fs) := by
                    unfold collectMulFactorsExt; rw [hn]
                    exact mulFactorsW_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[] (0, fs) hmf
                  have hbp := hK pi hpi _ hfp
                  rw [← hppB] at hbp
                  obtain ⟨hmap, hqterms⟩ := checkExclTerms_sound hK _ qIdxs qcols hex
                  intro w hw hne
                  have hw' : w ∈ (if swap then fs[0]! else fs[1]!).terms.toList.map (·.1 / 2) := by
                    rw [← hmap]; exact hw
                  have hne' : Affine.mainCur w ≠ (if swap then fs[1]! else fs[0]!) := by
                    rw [hpA]; exact hne
                  have hres := build_disjAdj_excl (zero_mem_of_getElem? hz) hcm hsc.2 hsc.1
                    swap hpc hqc hq2 hfc hbp hqterms hw' hne'
                  simpa [DisjSym, hpA] using hres
                · cases hm
          | _ => cases hm

theorem checkAdjList_sound {nodes : Array NodeView} {affs : Array (Option Affine)}
    {zeros : Array Nat} {nw : Radix16 NodeView} {aw : Radix16 (Option Affine)} {n : Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f →
      f.Holds (scanFixOut none (scanOut nodes zeros affs none)).1
        (scanFixOut none (scanOut nodes zeros affs none)).2.1
        (scanFixOut none (scanOut nodes zeros affs none)).2.2)
    (adjsR : Radix16 AdjRec) :
    ∀ (base : Nat) (specs : List AdjSpec),
      checkAdjList nw aw n zeros facts lim adjsR base specs = true →
      ∀ idx, base ≤ idx → idx < base + specs.length →
        ∀ rec, adjsR.get idx = some rec → AdjRecOk (BoolAnalysis.build nodes zeros affs) rec
  | _, [], _, _, hlo, hhi, _, _ => by simp at hhi; omega
  | base, s :: rest, hc, idx, hlo, hhi, rec, hrec => by
    simp only [checkAdjList, Bool.and_eq_true] at hc
    by_cases heq : idx = base
    · subst heq; exact checkAdjSpec_sound hn haffs hnodes hK hc.1 rec hrec
    · exact checkAdjList_sound hn haffs hnodes hK adjsR (base + 1) rest hc.2 idx (by omega)
        (by simp at hhi; omega) rec hrec

/-! ## `O(1)` Pairwise Disjointness Witness (`PairWit`) -/

/-- Compact witness certifying symmetric `ba.varsDisjoint u v ∧ ba.varsDisjoint v u` via
`O(1)` `Radix16` lookups into the pre-verified circuit tables. -/
inductive PairWit where
  | none
  | sum (sumId : Nat)
  | ups (upUId upVId sumId : Nat)
  | anc (ancUId ancVId adjId : Nat)
  | ancExcl (ancUId ancVId adjId w : Nat) (flip : Bool)

def checkPairWit (sumsR : Radix16 Affine) (nSums : Nat) (upsR : Radix16 (Nat × Nat)) (nUps : Nat)
    (ancsR : Radix16 (Nat × Affine)) (nAncs : Nat) (adjsR : Radix16 AdjRec) (nAdjs : Nat)
    (u v : Nat) : PairWit → Bool
  | .none => false
  | .sum sid =>
    u != v && decide (sid < nSums) &&
    match sumsR.get sid with
    | some S => S.terms.contains (2 * u, 1) && S.terms.contains (2 * v, 1)
    | none => false
  | .ups uid vid sid =>
    u != v && decide (uid < nUps) && decide (vid < nUps) && decide (sid < nSums) &&
    match upsR.get uid, upsR.get vid, sumsR.get sid with
    | some (u', a), some (v', b), some S =>
      u' == u && v' == v && a != b && S.terms.contains (2 * a, 1) && S.terms.contains (2 * b, 1)
    | _, _, _ => false
  | .anc uid vid jid =>
    u != v && decide (uid < nAncs) && decide (vid < nAncs) && decide (jid < nAdjs) &&
    match ancsR.get uid, ancsR.get vid, adjsR.get jid with
    | some (u', A), some (v', C), some (P, some Q, _) =>
      u' == u && v' == v && ((A == P && C == Q) || (A == Q && C == P))
    | _, _, _ => false
  | .ancExcl uid vid jid w flip =>
    u != v && decide (uid < nAncs) && decide (vid < nAncs) && decide (jid < nAdjs) &&
    match ancsR.get uid, ancsR.get vid, adjsR.get jid with
    | some (u', A), some (v', C), some (P, none, qcols) =>
      u' == u && v' == v && qcols.contains w &&
      if flip then C == P && A == Affine.mainCur w && Affine.mainCur w != P
      else A == P && C == Affine.mainCur w && Affine.mainCur w != P
    | _, _, _ => false

theorem checkPairWit_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hF : FinalP st le zwo ba)
    {sumsR : Radix16 Affine} {nSums : Nat}
    (hSums : ∀ sid < nSums, ∀ S, sumsR.get sid = some S → SumEntryOk st ba S)
    {upsR : Radix16 (Nat × Nat)} {nUps : Nat}
    (hUps : ∀ uid < nUps, ∀ u a, upsR.get uid = some (u, a) →
      a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true)
    {ancsR : Radix16 (Nat × Affine)} {nAncs : Nat}
    (hAncs : ∀ aid < nAncs, ∀ u A, ancsR.get aid = some (u, A) → AncEntryOk ba u A)
    {adjsR : Radix16 AdjRec} {nAdjs : Nat}
    (hAdjs : ∀ jid < nAdjs, ∀ rec, adjsR.get jid = some rec → AdjRecOk ba rec)
    {u v : Nat} {pw : PairWit}
    (hc : checkPairWit sumsR nSums upsR nUps ancsR nAncs adjsR nAdjs u v pw = true) :
    ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true := by
  cases pw with
  | none => cases hc
  | sum sid =>
    unfold checkPairWit at hc; dsimp only at hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨huv, hsid⟩, hm⟩ := hc
    cases hS : sumsR.get sid with
    | none => rw [hS] at hm; cases hm
    | some S =>
      rw [hS] at hm
      simp only [Bool.and_eq_true, Array.contains_iff_mem] at hm
      obtain ⟨id, _, hall⟩ := hSums sid hsid S hS
      obtain ⟨su, hsu, hsu', hmu⟩ := hall u (Array.mem_toList_iff.mpr hm.1)
      obtain ⟨sv, hsv, hsv', hmv⟩ := hall v (Array.mem_toList_iff.mpr hm.2)
      exact ⟨varsDisjoint_of_posSums ba huv hsu hsv hsu' hsv' hmu hmv,
        varsDisjoint_of_posSums ba (Ne.symm huv) hsv hsu hsv' hsu' hmv hmu⟩
  | ups uid vid sid =>
    unfold checkPairWit at hc; dsimp only at hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨huv, huid⟩, hvid⟩, hsid⟩, hm⟩ := hc
    cases hu : upsR.get uid with
    | none => rw [hu] at hm; cases hm
    | some pa =>
      rw [hu] at hm; obtain ⟨u', a⟩ := pa
      cases hv : upsR.get vid with
      | none => rw [hv] at hm; cases hm
      | some pb =>
        rw [hv] at hm; obtain ⟨v', b⟩ := pb
        cases hS : sumsR.get sid with
        | none => rw [hS] at hm; cases hm
        | some S =>
          rw [hS] at hm
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Array.contains_iff_mem] at hm
          obtain ⟨⟨⟨⟨hu', hv'⟩, hab⟩, haS⟩, hbS⟩ := hm
          subst hu' hv'
          have hua := hUps uid huid u' a hu
          have hvb := hUps vid hvid v' b hv
          obtain ⟨id, _, hall⟩ := hSums sid hsid S hS
          obtain ⟨sa, hsa, hsa', hma⟩ := hall a (Array.mem_toList_iff.mpr haS)
          obtain ⟨sb, hsb, hsb', hmb⟩ := hall b (Array.mem_toList_iff.mpr hbS)
          exact ⟨varsDisjoint_of_ups ba huv (hF.varLeWF.2 u') (hF.varLeWF.2 v') hua hvb hab hsa hsb hsa' hsb' hma hmb,
            varsDisjoint_of_ups ba (Ne.symm huv) (hF.varLeWF.2 v') (hF.varLeWF.2 u') hvb hua (Ne.symm hab) hsb hsa hsb' hsa' hmb hma⟩
  | anc uid vid jid =>
    unfold checkPairWit at hc; dsimp only at hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨huv, huid⟩, hvid⟩, hjid⟩, hm⟩ := hc
    cases hu : ancsR.get uid with
    | none => rw [hu] at hm; cases hm
    | some pa =>
      rw [hu] at hm; obtain ⟨u', A⟩ := pa
      cases hv : ancsR.get vid with
      | none => rw [hv] at hm; cases hm
      | some pb =>
        rw [hv] at hm; obtain ⟨v', C⟩ := pb
        cases hj : adjsR.get jid with
        | none => rw [hj] at hm; cases hm
        | some rec =>
          rw [hj] at hm; obtain ⟨P, cOpt, qcols⟩ := rec
          cases cOpt with
          | none => cases hm
          | some Q =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
            obtain ⟨⟨hu', hv'⟩, hAC⟩ := hm
            subst hu' hv'
            obtain ⟨ancU, sa, hau, hmu, _, hsa⟩ := hAncs uid huid u' A hu
            obtain ⟨ancV, tc, hav, hmv, _, htc⟩ := hAncs vid hvid v' C hv
            have hsym : DisjSym ba P Q := hAdjs jid hjid (P, some Q, qcols) hj
            rcases hAC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · obtain ⟨hs1, hm1⟩ := hsym.1 sa tc hsa htc
              obtain ⟨hs2, hm2⟩ := hsym.2 tc sa htc hsa
              exact ⟨varsDisjoint_of_anc ba huv hau hav hmu hmv hs1 hm1,
                varsDisjoint_of_anc ba (Ne.symm huv) hav hau hmv hmu hs2 hm2⟩
            · obtain ⟨hs1, hm1⟩ := hsym.2 sa tc hsa htc
              obtain ⟨hs2, hm2⟩ := hsym.1 tc sa htc hsa
              exact ⟨varsDisjoint_of_anc ba huv hau hav hmu hmv hs1 hm1,
                varsDisjoint_of_anc ba (Ne.symm huv) hav hau hmv hmu hs2 hm2⟩
  | ancExcl uid vid jid w flip =>
    unfold checkPairWit at hc; dsimp only at hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨huv, huid⟩, hvid⟩, hjid⟩, hm⟩ := hc
    cases hu : ancsR.get uid with
    | none => rw [hu] at hm; cases hm
    | some pa =>
      rw [hu] at hm; obtain ⟨u', A⟩ := pa
      cases hv : ancsR.get vid with
      | none => rw [hv] at hm; cases hm
      | some pb =>
        rw [hv] at hm; obtain ⟨v', C⟩ := pb
        cases hj : adjsR.get jid with
        | none => rw [hj] at hm; cases hm
        | some rec =>
          rw [hj] at hm; obtain ⟨P, cOpt, qcols⟩ := rec
          cases cOpt with
          | some _ => cases hm
          | none =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm
            obtain ⟨⟨⟨hu', hv'⟩, hw⟩, hfl⟩ := hm
            subst hu' hv'
            obtain ⟨ancU, sa, hau, hmu, _, hsa⟩ := hAncs uid huid u' A hu
            obtain ⟨ancV, tc, hav, hmv, _, htc⟩ := hAncs vid hvid v' C hv
            have hex : ∀ w' ∈ qcols, Affine.mainCur w' ≠ P → DisjSym ba P (Affine.mainCur w') :=
              hAdjs jid hjid (P, none, qcols) hj
            cases flip with
            | true =>
              simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hfl
              obtain ⟨⟨rfl, rfl⟩, hne⟩ := hfl
              have hsym := hex w hw hne
              obtain ⟨hs1, hm1⟩ := hsym.2 sa tc hsa htc
              obtain ⟨hs2, hm2⟩ := hsym.1 tc sa htc hsa
              exact ⟨varsDisjoint_of_anc ba huv hau hav hmu hmv hs1 hm1,
                varsDisjoint_of_anc ba (Ne.symm huv) hav hau hmv hmu hs2 hm2⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hfl
              obtain ⟨⟨rfl, rfl⟩, hne⟩ := hfl
              have hsym := hex w hw hne
              obtain ⟨hs1, hm1⟩ := hsym.1 sa tc hsa htc
              obtain ⟨hs2, hm2⟩ := hsym.2 tc sa htc hsa
              exact ⟨varsDisjoint_of_anc ba huv hau hav hmu hmv hs1 hm1,
                varsDisjoint_of_anc ba (Ne.symm huv) hav hau hmv hmu hs2 hm2⟩

/-! ## Pairwise Matrix Checkers -/

def checkRowRel {α : Type} (chk : α → α → PairWit → Bool) (x : α) :
    List α → List PairWit → Bool
  | [], [] => true
  | y :: ys, pw :: pws => chk x y pw && checkRowRel chk x ys pws
  | _, _ => false

def checkPwRel {α : Type} (chk : α → α → PairWit → Bool) :
    List α → List (List PairWit) → Bool
  | [], [] => true
  | x :: xs, row :: rows => checkRowRel chk x xs row && checkPwRel chk xs rows
  | _, _ => false

theorem checkRowRel_sound {α : Type} {chk : α → α → PairWit → Bool} {R : α → α → Prop}
    (hsound : ∀ x y pw, chk x y pw = true → R x y) (x : α) :
    ∀ (ys : List α) (pws : List PairWit), checkRowRel chk x ys pws = true → ∀ y ∈ ys, R x y
  | [], [], _, _, hy => by cases hy
  | [], _ :: _, hc, _, _ => by simp [checkRowRel] at hc
  | _ :: _, [], hc, _, _ => by simp [checkRowRel] at hc
  | y :: ys, pw :: pws, hc, z, hz => by
    simp only [checkRowRel, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hsound x z pw hc.1
    · exact checkRowRel_sound hsound x ys pws hc.2 z hmem

theorem checkPwRel_sound {α : Type} {chk : α → α → PairWit → Bool} {R : α → α → Prop}
    (hsound : ∀ x y pw, chk x y pw = true → R x y) :
    ∀ (xs : List α) (mat : List (List PairWit)), checkPwRel chk xs mat = true → xs.Pairwise R
  | [], [], _ => .nil
  | [], _ :: _, hc => by simp [checkPwRel] at hc
  | _ :: _, [], hc => by simp [checkPwRel] at hc
  | x :: xs, row :: rows, hc => by
    simp only [checkPwRel, Bool.and_eq_true] at hc
    exact List.pairwise_cons.mpr
      ⟨checkRowRel_sound hsound x xs row hc.1, checkPwRel_sound hsound xs rows hc.2⟩

/-! ## Per-Lookup Witness and Unified Checker `checkDynBCW` -/

/-- Non-negativity witness for a dynamic lookup tag. -/
inductive NegWit where
  | posOnly
  | buckets (negPw : List (List PairWit)) (doms : List (Nat × Nat × Nat))
  | sumAnc (posCol posRowIdx : Nat) (negPw : List (List PairWit))
      (ancs : List (Nat × List (Sum Nat PairWit)))

/-- Upper-bound (`< 16`) witness for a dynamic lookup tag. -/
inductive UbWit where
  | sum
  | outlier (B : List Nat) (M : Nat) (posPw : List (List PairWit))

/-- Complete per-circuit witness bundle for `keyCircuitHasForbiddenMemseg_false_of_dynWitBC`. -/
structure DynWitBCData where
  facts : Radix16 DFact
  baseSpecs : List BaseSpec
  rounds : List (List DerivStep)
  colBool : Radix16 Nat
  sumsR : Radix16 Affine
  sumSpecs : List (Nat × List Nat)
  upsR : Radix16 (Nat × Nat)
  upSpecs : List UpSpec
  ancsR : Radix16 (Nat × Affine)
  ancSpecs : List (Nat × List IdxStep)
  adjsR : Radix16 AdjRec
  adjSpecs : List AdjSpec
  lks : List (Option (NegWit × UbWit))

def checkRowColNz (rows : List (List (Nat × Nat))) (rowIdx col : Nat) : Bool :=
  match rows[rowIdx]? with
  | some row => rowOf row col % GOLDILOCKS_P_NAT != 0
  | none => false

def checkSignedTermsW (facts : Radix16 DFact) (lim : Nat) (colBool : Radix16 Nat)
    (ts : List (Nat × Nat)) : Bool :=
  ts.all fun (k, c) =>
    k % 2 == 0 &&
    ((decide (1 ≤ c) && decide (c ≤ 64)) || decide (GOLDILOCKS_P_MINUS_1 - 63 ≤ c)) &&
    match colBool.get (k / 2) with
    | some fid => decide (fid < lim) && (facts.get fid == some (.bool (Affine.mainCur (k / 2))))
    | none => false

def checkBucketsDoms (upsR : Radix16 (Nat × Nat)) (nUps : Nat) (rows : List (List (Nat × Nat)))
    (posCols : List Nat) : List Nat → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | n :: ns, (pCol, upId, rowIdx) :: ds =>
    posCols.contains pCol && checkRowColNz rows rowIdx pCol &&
    decide (upId < nUps) && (upsR.get upId == some (n, pCol)) &&
    checkBucketsDoms upsR nUps rows posCols ns ds
  | _, _ => false

def checkSumAncTerms (chkP : Nat → Nat → PairWit → Bool) (rows : List (List (Nat × Nat)))
    (posCols : List Nat) (n : Nat) : List (Nat × Nat) → List (Sum Nat PairWit) → Bool
  | [], [] => true
  | (k, coeff) :: ts, .inl rowIdx :: ws =>
    k % 2 == 0 && coeff == 1 && posCols.contains (k / 2) &&
      checkRowColNz rows rowIdx (k / 2) && checkSumAncTerms chkP rows posCols n ts ws
  | (k, coeff) :: ts, .inr pw :: ws =>
    k % 2 == 0 && coeff == 1 && chkP n (k / 2) pw && checkSumAncTerms chkP rows posCols n ts ws
  | _, _ => false

def checkSumAncList (ancsR : Radix16 (Nat × Affine)) (nAncs : Nat)
    (chkP : Nat → Nat → PairWit → Bool) (rows : List (List (Nat × Nat))) (posCols : List Nat) :
    List Nat → List (Nat × List (Sum Nat PairWit)) → Bool
  | [], [] => true
  | n :: ns, (ancId, tws) :: rest =>
    decide (ancId < nAncs) &&
    (match ancsR.get ancId with
     | some (n', sAff) =>
       n' == n && sAff.c == 0 && !sAff.terms.isEmpty &&
         checkSumAncTerms chkP rows posCols n sAff.terms.toList tws
     | none => false) &&
    checkSumAncList ancsR nAncs chkP rows posCols ns rest
  | _, _ => false

def checkLkBC (aw : Radix16 (Option Affine)) (n : Nat) (rows : List (List (Nat × Nat)))
    (w : DynWitBCData) (lim : Nat) (lk : Lookup) : Option (NegWit × UbWit) → Bool
  | none =>
    if decide (lk.multiplicity < n) && ((aw.getD lk.multiplicity none).bind Affine.asConst? == some 0) then
      true
    else
      match lk.args[0]? with
      | some chId =>
        decide (chId < n) &&
        match (aw.getD chId none).bind Affine.asConst? with
        | some v => v != AdmissionSpec.MEMSEG_CHANNEL
        | none => false
      | none => false
  | some (negW, ubW) =>
    match lk.args[0]? with
    | none => false
    | some chId =>
      decide (chId < n) &&
      match aw.getD chId none with
      | none => false
      | some ca =>
        let ts := ca.terms.toList
        let pTerms := posTermsOf ts
        let pCols := posColsOf ts
        let nCols := negColsOf ts
        let chkP := checkPairWit w.sumsR w.sumSpecs.length w.upsR w.upSpecs.length
          w.ancsR w.ancSpecs.length w.adjsR w.adjSpecs.length
        ca.asConst?.isNone &&
        checkSignedTermsW w.facts lim w.colBool ts &&
        decide (ca.c ≤ 64) &&
        decide (ca.c + coeffSum pTerms ≤ MAX_NONNEG_SEND_BOUND) &&
        (match negW with
         | .posOnly => (negTermsOf ts).isEmpty
         | .buckets negPw doms =>
           checkPwRel chkP nCols negPw &&
           checkBucketsDoms w.upsR w.upSpecs.length rows pCols nCols doms
         | .sumAnc posCol posRowIdx negPw ancs =>
           ca.c == 0 && pCols.contains posCol && checkRowColNz rows posRowIdx posCol &&
           checkPwRel chkP nCols negPw &&
           checkSumAncList w.ancsR w.ancSpecs.length chkP rows pCols nCols ancs) &&
        (match ubW with
         | .sum => decide (ca.c + coeffSum pTerms < 16)
         | .outlier B M posPw =>
           pTerms.all (fun t => decide (t.2 ≤ M)) &&
           decide (ca.c + coeffSum (pTerms.filter (fun t => decide (t.1 / 2 ∈ B))) + M < 16) &&
           checkPwRel (fun x y pw =>
             decide (x.1 / 2 ∈ B) || decide (y.1 / 2 ∈ B) || chkP (x.1 / 2) (y.1 / 2) pw)
             pTerms posPw)

def checkLkBCList (aw : Radix16 (Option Affine)) (n : Nat) (rows : List (List (Nat × Nat)))
    (w : DynWitBCData) (lim : Nat) : List Lookup → List (Option (NegWit × UbWit)) → Bool
  | [], [] => true
  | lk :: lks, wt :: wts => checkLkBC aw n rows w lim lk wt && checkLkBCList aw n rows w lim lks wts
  | _, _ => false

/-- Complete kernel-decidable Tier B+C checker for a dynamic-channel circuit. -/
def checkDynBCW (nw : Radix16 NodeView) (aw : Radix16 (Option Affine)) (n : Nat)
    (zeros : Array Nat) (lks : List Lookup) (rows : List (List (Nat × Nat)))
    (w : DynWitBCData) : Bool :=
  let nBase := w.baseSpecs.length
  let lim := totalRoundFacts nBase w.rounds
  decide (w.rounds.length ≤ 128) &&
  checkBaseList nw aw n zeros w.facts 0 w.baseSpecs &&
  checkRounds w.facts nBase w.rounds &&
  checkSumList w.facts lim w.sumsR 0 w.sumSpecs &&
  checkUpList w.facts lim w.upsR 0 w.upSpecs &&
  checkAncList w.facts lim w.ancsR 0 w.ancSpecs &&
  checkAdjList nw aw n zeros w.facts lim w.adjsR 0 w.adjSpecs &&
  checkLkBCList aw n rows w lim lks w.lks

/-! ## Soundness Proofs -/

private theorem rowColNz_sound {rows : List (List (Nat × Nat))} {rowIdx col : Nat}
    (hc : checkRowColNz rows rowIdx col = true) :
    ∃ row ∈ rows, rowOf row col % GOLDILOCKS_P_NAT ≠ 0 := by
  unfold checkRowColNz at hc
  cases hr : rows[rowIdx]? with
  | none => rw [hr] at hc; cases hc
  | some row =>
    rw [hr] at hc
    simp only [bne_iff_ne, ne_eq] at hc
    have hmem : row ∈ rows := by
      cases Nat.lt_or_ge rowIdx rows.length with
      | inl hlt =>
        have heq : rows[rowIdx] = row := by rw [List.getElem?_eq_getElem hlt] at hr; exact Option.some.inj hr
        rw [← heq]; exact List.getElem_mem hlt
      | inr hge => rw [List.getElem?_eq_none hge] at hr; cases hr
    exact ⟨row, hmem, hc⟩

private theorem checkSignedTermsW_sound {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hF : FinalP st le zwo ba) {facts : Radix16 DFact} {lim : Nat}
    (hK : ∀ idx < lim, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    {colBool : Radix16 Nat} {ts : List (Nat × Nat)}
    (hc : checkSignedTermsW facts lim colBool ts = true) :
    SignedTerms ba ts := by
  intro t ht
  unfold checkSignedTermsW at hc
  have h1 := List.all_eq_true.mp hc t ht
  obtain ⟨k, c⟩ := t
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨hk, hcoeff⟩, hm⟩ := h1
  cases hcb : colBool.get (k / 2) with
  | none => rw [hcb] at hm; cases hm
  | some fid =>
    rw [hcb] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    exact ⟨hk, hF.varBool (k / 2) (hK fid hm.1 _ hm.2), hcoeff⟩

private theorem checkBucketsDoms_sound {ba : BoolAnalysis}
    {upsR : Radix16 (Nat × Nat)} {nUps : Nat}
    (hUps : ∀ uid < nUps, ∀ u a, upsR.get uid = some (u, a) →
      a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true)
    {rows : List (List (Nat × Nat))}
    (hNz : ∀ row ∈ rows, ∀ col, rowOf row col % GOLDILOCKS_P_NAT ≠ 0 → ba.zeroVars.contains col = false)
    (posCols : List Nat) :
    ∀ (ns : List Nat) (ds : List (Nat × Nat × Nat)),
      checkBucketsDoms upsR nUps rows posCols ns ds = true →
      ∀ n ∈ ns, ∃ p ∈ posCols, ba.zeroVars.contains p = false ∧
        (n = p ∨ (ba.varLe.getD n rawSetEmpty).contains p = true)
  | [], [], _, _, hn => by cases hn
  | [], _ :: _, hc, _, _ => by simp [checkBucketsDoms] at hc
  | _ :: _, [], hc, _, _ => by simp [checkBucketsDoms] at hc
  | n :: ns, (pCol, upId, rowIdx) :: ds, hc, x, hx => by
    simp only [checkBucketsDoms, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hp, hrow⟩, hup⟩, hget⟩, hrest⟩ := hc
    rcases List.mem_cons.mp hx with rfl | hmem
    · obtain ⟨row, hrm, hnz⟩ := rowColNz_sound hrow
      have hdom := hUps upId hup x pCol hget
      exact ⟨pCol, hp, hNz row hrm pCol hnz, hdom.imp Eq.symm id⟩
    · exact checkBucketsDoms_sound hUps hNz posCols ns ds hrest x hmem

private theorem checkSumAncTerms_sound {ba : BoolAnalysis}
    {chkP : Nat → Nat → PairWit → Bool}
    (hP : ∀ u v pw, chkP u v pw = true → ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true)
    {rows : List (List (Nat × Nat))}
    (hNz : ∀ row ∈ rows, ∀ col, rowOf row col % GOLDILOCKS_P_NAT ≠ 0 → ba.zeroVars.contains col = false)
    (posCols : List Nat) (n : Nat) :
    ∀ (ts : List (Nat × Nat)) (ws : List (Sum Nat PairWit)),
      checkSumAncTerms chkP rows posCols n ts ws = true →
      ∀ t ∈ ts, t.1 % 2 = 0 ∧ t.2 = 1 ∧
        ((t.1 / 2 ∈ posCols ∧ ba.zeroVars.contains (t.1 / 2) = false) ∨
          ba.varsDisjoint n (t.1 / 2) = true)
  | [], [], _, _, ht => by cases ht
  | [], _ :: _, hc, _, _ => by simp [checkSumAncTerms] at hc
  | _ :: _, [], hc, _, _ => by simp [checkSumAncTerms] at hc
  | (k, coeff) :: ts, .inl rowIdx :: ws, hc, t, ht => by
    simp only [checkSumAncTerms, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨⟨⟨hk, h1⟩, hp⟩, hrow⟩, hrest⟩ := hc
    rcases List.mem_cons.mp ht with rfl | hmem
    · obtain ⟨row, hrm, hnz⟩ := rowColNz_sound hrow
      exact ⟨hk, h1, Or.inl ⟨hp, hNz row hrm _ hnz⟩⟩
    · exact checkSumAncTerms_sound hP hNz posCols n ts ws hrest t hmem
  | (k, coeff) :: ts, .inr pw :: ws, hc, t, ht => by
    simp only [checkSumAncTerms, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hk, h1⟩, hpw⟩, hrest⟩ := hc
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact ⟨hk, h1, Or.inr (hP n (k / 2) pw hpw).1⟩
    · exact checkSumAncTerms_sound hP hNz posCols n ts ws hrest t hmem

private theorem build_varAnc_wf (nodes : Array NodeView) (zeros : Array Nat)
    (affs : Array (Option Affine)) :
    (BoolAnalysis.build nodes zeros affs).varAnc.WF := by
  refine build_decomp nodes zeros affs (fun ba => ba.varAnc.WF) ?_
  intro s1 rz bp bl zf out d1 d2 d3 tagEqs vb vl1 le2 leVec va mb gv vps _ _ _ _ _ _ _ hvb _ _ hva
  dsimp only
  rw [hva, Std.HashSet.Raw.forIn_eq_forIn_toList (by rw [hvb]; exact loop6_wf out.1)]
  exact forIn_list_inv
    (fun s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Array Nat) => s.2.WF)
    _ _ _ rawMapEmpty_wf fun w _ s hs => by
      obtain ⟨s', hst, hwf', _⟩ := loop10_step out.1 leVec w s hs
      rw [hst]; exact hwf'

private theorem checkSumAncList_sound {ba : BoolAnalysis} (hAncWF : ba.varAnc.WF)
    {ancsR : Radix16 (Nat × Affine)} {nAncs : Nat}
    (hAncs : ∀ aid < nAncs, ∀ u A, ancsR.get aid = some (u, A) → AncEntryOk ba u A)
    {chkP : Nat → Nat → PairWit → Bool}
    (hP : ∀ u v pw, chkP u v pw = true → ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true)
    {rows : List (List (Nat × Nat))}
    (hNz : ∀ row ∈ rows, ∀ col, rowOf row col % GOLDILOCKS_P_NAT ≠ 0 → ba.zeroVars.contains col = false)
    (posCols : List Nat) :
    ∀ (ns : List Nat) (ancs : List (Nat × List (Sum Nat PairWit))),
      checkSumAncList ancsR nAncs chkP rows posCols ns ancs = true →
      ∀ n ∈ ns, ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
        let sAff := ba.affs[aid]!
        sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
          ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
            ((t.1 / 2 ∈ posCols ∧ ba.zeroVars.contains (t.1 / 2) = false) ∨
              ba.varsDisjoint n (t.1 / 2) = true)
  | [], [], _, _, hn => by cases hn
  | [], _ :: _, hc, _, _ => by simp [checkSumAncList] at hc
  | _ :: _, [], hc, _, _ => by simp [checkSumAncList] at hc
  | n :: ns, (ancId, tws) :: rest, hc, x, hx => by
    simp only [checkSumAncList, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨haid, hm⟩, hrest⟩ := hc
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases hg : ancsR.get ancId with
      | none => rw [hg] at hm; cases hm
      | some pa =>
        rw [hg] at hm; obtain ⟨n', sAff⟩ := pa
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
        obtain ⟨⟨⟨hn', hsc⟩, hsne⟩, hts⟩ := hm
        subst hn'
        obtain ⟨anc, aid, hvarAnc, hmemA, haff, _⟩ := hAncs ancId haid n' sAff hg
        have hgetD : ba.varAnc.getD n' #[] = anc := by
          rw [Std.HashMap.Raw.getD_eq_getD_getElem? hAncWF, hvarAnc]; rfl
        refine ⟨aid, hgetD ▸ hmemA, ?_, ?_, ?_⟩
        · rw [haff]; exact hsc
        · rw [haff]; exact hsne
        · rw [haff]; exact checkSumAncTerms_sound hP hNz posCols n' sAff.terms.toList tws hts
    · exact checkSumAncList_sound hAncWF hAncs hP hNz posCols ns rest hrest x hmem

private theorem posTerms_of_negEmpty {ba : BoolAnalysis} {ts : List (Nat × Nat)}
    (hs : SignedTerms ba ts) (hne : (negTermsOf ts).isEmpty = true) :
    PosTerms ba ts ∧ posTermsOf ts = ts := by
  have hnegNil : negTermsOf ts = [] := List.isEmpty_iff.mp hne
  have hallPos : ∀ t ∈ ts, isPosCoeff t.2 = true := by
    intro t ht
    cases hp : isPosCoeff t.2 with
    | true => rfl
    | false =>
      exfalso
      have hm : t ∈ negTermsOf ts := List.mem_filter.mpr ⟨ht, by simp [hp]⟩
      rw [hnegNil] at hm; cases hm
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨hk, hvb, _⟩ := hs t ht
    have hp := hallPos t ht
    unfold isPosCoeff at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨hk, hvb, hp.1, hp.2⟩
  · unfold posTermsOf
    exact List.filter_eq_self.mpr hallPos

private theorem checkLkBC_sound {cv : CircuitView} {affs : Array (Option Affine)}
    {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    {aw : Radix16 (Option Affine)} {n : Nat} {w : DynWitBCData}
    {rows : List (List (Nat × Nat))} {lim : Nat}
    (hn : cv.nodes.size = n)
    (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hF : FinalP st le zwo ba)
    (hK : ∀ idx < lim, ∀ f, w.facts.get idx = some f → f.Holds st le zwo)
    (hSums : ∀ sid < w.sumSpecs.length, ∀ S, w.sumsR.get sid = some S → SumEntryOk st ba S)
    (hUps : ∀ uid < w.upSpecs.length, ∀ u a, w.upsR.get uid = some (u, a) →
      a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true)
    (hAncWF : ba.varAnc.WF)
    (hAncs : ∀ aid < w.ancSpecs.length, ∀ u A, w.ancsR.get aid = some (u, A) → AncEntryOk ba u A)
    (hAdjs : ∀ jid < w.adjSpecs.length, ∀ rec, w.adjsR.get jid = some rec → AdjRecOk ba rec)
    (hNz : ∀ row ∈ rows, ∀ col, rowOf row col % GOLDILOCKS_P_NAT ≠ 0 → ba.zeroVars.contains col = false)
    (lk : Lookup) (wt : Option (NegWit × UbWit))
    (hc : checkLkBC aw n rows w lim lk wt = true) :
    LkOK cv affs ba ⟨lk.multiplicity, lk.args⟩ := by
  have hP : ∀ u v pw, checkPairWit w.sumsR w.sumSpecs.length w.upsR w.upSpecs.length
      w.ancsR w.ancSpecs.length w.adjsR w.adjSpecs.length u v pw = true →
      ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true :=
    fun _ _ _ hp => checkPairWit_sound hF hSums hUps hAncs hAdjs hp
  cases wt with
  | none =>
    unfold checkLkBC at hc
    dsimp only at hc
    split at hc
    · rename_i h0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
      refine Or.inl ?_
      change (affs[lk.multiplicity]?.join).bind Affine.asConst? = some 0
      rw [haffs lk.multiplicity h0.1]
      exact h0.2
    · cases harg : lk.args[0]? with
      | none => rw [harg] at hc; cases hc
      | some chId =>
        rw [harg] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hchLt, hv⟩ := hc
        cases hval : (aw.getD chId none).bind Affine.asConst? with
        | none => rw [hval] at hv; cases hv
        | some v =>
          rw [hval] at hv
          simp only [bne_iff_ne, ne_eq] at hv
          have hne : lk.args.isEmpty = false := by
            cases hE : lk.args.isEmpty with
            | false => rfl
            | true =>
              exfalso
              have hsz : lk.args.size = 0 := by rw [Array.isEmpty_iff.mp hE]; rfl
              rw [Array.getElem?_eq_none (by omega)] at harg; cases harg
          have h0eq : lk.args[0]! = chId := by
            have h0lt : 0 < lk.args.size := by
              cases Nat.lt_or_ge 0 lk.args.size with
              | inl h => exact h
              | inr h => rw [Array.getElem?_eq_none h] at harg; cases harg
            rw [getElem!_pos lk.args 0 h0lt]
            rw [Array.getElem?_eq_getElem h0lt] at harg
            exact Option.some.inj harg
          refine Or.inr (Or.inl ⟨hne, v, ?_, hv⟩)
          change (affs[lk.args[0]!]?.join).bind Affine.asConst? = some v
          rw [h0eq, haffs chId hchLt]
          exact hval
  | some p =>
    obtain ⟨negW, ubW⟩ := p
    unfold checkLkBC at hc; dsimp only at hc
    cases harg : lk.args[0]? with
    | none => rw [harg] at hc; cases hc
    | some chId =>
      rw [harg] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hchLt, hm⟩ := hc
      cases haw : aw.getD chId none with
      | none => rw [haw] at hm; cases hm
      | some ca =>
        rw [haw] at hm
        dsimp only at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨⟨⟨⟨⟨hnc, hsig⟩, hc64⟩, hsumMax⟩, hnegB⟩, hubB⟩ := hm
        have hnc' : ca.asConst? = none := Option.isNone_iff_eq_none.mp hnc
        have hne : lk.args.isEmpty = false := by
          cases hE : lk.args.isEmpty with
          | false => rfl
          | true =>
            exfalso
            have hsz : lk.args.size = 0 := by rw [Array.isEmpty_iff.mp hE]; rfl
            rw [Array.getElem?_eq_none (by omega)] at harg; cases harg
        have h0eq : lk.args[0]! = chId := by
          have h0lt : 0 < lk.args.size := by
            cases Nat.lt_or_ge 0 lk.args.size with
            | inl h => exact h
            | inr h => rw [Array.getElem?_eq_none h] at harg; cases harg
          rw [getElem!_pos lk.args 0 h0lt]
          rw [Array.getElem?_eq_getElem h0lt] at harg
          exact Option.some.inj harg
        have hca : affs[chId]? = some (some ca) := by
          have hj : affs[chId]?.join = some ca := by rw [haffs chId hchLt, haw]
          cases hget : affs[chId]? with
          | none => rw [hget] at hj; cases hj
          | some opt => rw [hget] at hj; cases opt with | none => cases hj | some a => cases hj; rfl
        have hSigned : SignedTerms ba ca.terms.toList := checkSignedTermsW_sound hF hK hsig
        have hsub := dropZeroVars_terms_sublist ba ca
        have hpsub := posTermsOf_sublist hsub
        have hnsub := negColsOf_sublist hsub
        have hcd := dropZeroVars_c ba ca
        have hcs := coeffSum_sublist hpsub
        -- 1. Unpeeled bound on `ba.dropZeroVars ca`
        have hubUnp : ∃ u, ba.nonnegBoolAffBoundUnpeeled (ba.dropZeroVars ca) = some u ∧
            (u = 1 ∨ u ≤ ca.c + coeffSum (posTermsOf ca.terms.toList)) := by
          cases negW with
          | posOnly =>
            obtain ⟨hPos, hEq⟩ := posTerms_of_negEmpty hSigned hnegB
            have hsum' : (ba.dropZeroVars ca).c + coeffSum (ba.dropZeroVars ca).terms.toList ≤
                MAX_NONNEG_SEND_BOUND := by
              have := coeffSum_sublist hsub; rw [hEq] at hsumMax; omega
            obtain ⟨u, hu, hle⟩ := unpeeled_pos ba (ba.dropZeroVars ca) (hPos.sublist hsub)
              (by omega) hsum'
            refine ⟨u, hu, hle.imp id fun h => ?_⟩
            have := coeffSum_sublist hsub; rw [hEq]; omega
          | buckets negPw doms =>
            simp only [Bool.and_eq_true] at hnegB
            have hnegDisj := checkPwRel_sound hP _ negPw hnegB.1
            have hdom := checkBucketsDoms_sound hUps hNz (posColsOf ca.terms.toList) _ doms hnegB.2
            obtain ⟨u, hu, hle⟩ := unpeeled_buckets ba (ba.dropZeroVars ca) (hSigned.sublist hsub)
              (by omega) (by omega) (hnegDisj.sublist hnsub) fun n hn => by
                obtain ⟨p, hp, hnz, hleP⟩ := hdom n (hnsub.subset hn)
                exact ⟨p, mem_posColsOf_dropZeroVars ba ca hSigned hp hnz, hleP⟩
            exact ⟨u, hu, hle.imp id fun h => by omega⟩
          | sumAnc posCol posRowIdx negPw ancs =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hnegB
            obtain ⟨⟨⟨⟨hc0, hposMem⟩, hposRow⟩, hnegPwB⟩, hancsB⟩ := hnegB
            obtain ⟨row0, hrm0, hnz0⟩ := rowColNz_sound hposRow
            have hposNe : posColsOf (ba.dropZeroVars ca).terms.toList ≠ [] := by
              have hmem := mem_posColsOf_dropZeroVars ba ca hSigned hposMem (hNz row0 hrm0 posCol hnz0)
              intro he; rw [he] at hmem; cases hmem
            have hnegDisj := checkPwRel_sound hP _ negPw hnegPwB
            have hancs' := checkSumAncList_sound hAncWF hAncs hP hNz (posColsOf ca.terms.toList) _ ancs hancsB
            obtain ⟨u, hu, hle⟩ := unpeeled_sum_anc ba (ba.dropZeroVars ca) (hSigned.sublist hsub)
              (by omega) (by omega) hposNe (hnegDisj.sublist hnsub) fun n hn => by
                obtain ⟨aid, haid, hsc, hsne, hts⟩ := hancs' n (hnsub.subset hn)
                refine ⟨aid, haid, hsc, hsne, fun t ht => ?_⟩
                obtain ⟨h1, h2, h3⟩ := hts t ht
                exact ⟨h1, h2, h3.elim (fun ⟨hp, hnz⟩ => Or.inl (mem_posColsOf_dropZeroVars ba ca hSigned hp hnz)) Or.inr⟩
            exact ⟨u, hu, hle.imp id fun h => by omega⟩
        -- 2. Upper bound `< 16` via sum or weighted outlier bound
        have hbnd : ca.c + coeffSum (posTermsOf ca.terms.toList) < 16 ∨
            ∃ (B : List Nat) (M : Nat),
              (∀ t ∈ posTermsOf ca.terms.toList, t.2 ≤ M) ∧
              (posTermsOf ca.terms.toList).Pairwise (OutRel ba B) ∧
              ca.c + coeffSum ((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) + M < 16 := by
          cases ubW with
          | sum =>
            simp only [decide_eq_true_eq] at hubB
            exact Or.inl hubB
          | outlier B M posPw =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hubB
            obtain ⟨⟨hM, hlt16⟩, hpwB⟩ := hubB
            refine Or.inr ⟨B, M, fun t ht => by simpa using List.all_eq_true.mp hM t ht, ?_, hlt16⟩
            refine checkPwRel_sound (R := OutRel ba B) (fun x y pw h => ?_) _ posPw hpwB
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (hP _ _ pw h3))
        refine Or.inr (Or.inr ⟨hne, ?_, ca, ?_, hnc', nonnegBoolAffBound_of_unpeeled_weighted ba ca hSigned hubUnp hbnd⟩)
        · change lk.args[0]! < cv.nodes.size
          rw [h0eq, hn]; exact hchLt
        · change affs[lk.args[0]!]? = some (some ca)
          rw [h0eq]; exact hca

private theorem checkLkBCList_sound {cv : CircuitView} {affs : Array (Option Affine)}
    {ba : BoolAnalysis} {aw : Radix16 (Option Affine)} {n : Nat} {w : DynWitBCData}
    {rows : List (List (Nat × Nat))} {lim : Nat}
    (h1 : ∀ lk wt, checkLkBC aw n rows w lim lk wt = true →
      LkOK cv affs ba ⟨lk.multiplicity, lk.args⟩) :
    ∀ (lks : List Lookup) (wts : List (Option (NegWit × UbWit))),
      checkLkBCList aw n rows w lim lks wts = true →
      ∀ lk ∈ lks, LkOK cv affs ba ⟨lk.multiplicity, lk.args⟩
  | [], [], _, _, h => by cases h
  | [], _ :: _, hc, _, _ => by simp [checkLkBCList] at hc
  | _ :: _, [], hc, _, _ => by simp [checkLkBCList] at hc
  | lk :: lks, wt :: wts, hc, x, hx => by
    simp only [checkLkBCList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h1 x wt hc.1
    · exact checkLkBCList_sound h1 lks wts hc.2 x hmem

/-! ## Unified Tier B + Tier C Per-Circuit Capstone -/

/-- **Unified per-circuit certificate (Tier A/B/C):** proves
`Pinned.keyCircuitHasForbiddenMemseg c = false` for any dynamic-channel circuit via
round-batched derived facts, pre-verified `Radix16` tables, weighted clique bounds, and
(for Tier C negative-term tags) sharded `MultiRowsOk` sparse witness rows. -/
theorem keyCircuitHasForbiddenMemseg_false_of_dynWitBC {c : KeyCircuit}
    {aw : Radix16 (Option Affine)} {nw : Radix16 NodeView}
    {nodesT : SegTree (Node Goldilocks)} {zerosT : SegTree Nat}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (hZeros : c.graph.zeros.toList = zerosT.flatten)
    (rows : List (List (Nat × Nat)))
    (hRows : rows = [] ∨ MultiRowsOk nw aw c.graph.nodes.size rows zerosT)
    (w : DynWitBCData)
    (hchk : checkDynBCW nw aw c.graph.nodes.size c.graph.zeros c.graph.lookups.toList rows w = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  unfold checkDynBCW at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hbase⟩, hrounds⟩, hsums⟩, hups⟩, hancs⟩, hadjs⟩, hlks⟩ := hchk
  let cv := Pinned.KeyCircuit.toAdmissionView c
  let affs := computeAffines cv.nodes false
  have hn : cv.nodes.size = c.graph.nodes.size := by simp [cv, Pinned.KeyCircuit.toAdmissionView]
  have haffs : ∀ j < c.graph.nodes.size, affs[j]?.join = aw.getD j none :=
    computeAffines_join_of_affWit hNodes hCap hAffWit
  have hnodes : ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v → cv.nodes[j]? = some v :=
    nodesSparse_view hNodes hNW
  have hinv := scanOut_bsInv cv.nodes cv.zeros affs
  have hg := scanFixOut_good none (scanOut cv.nodes cv.zeros affs none) hinv
  have hF := build_final cv.nodes cv.zeros affs hinv
  have hK := build_facts_of_rounds hn haffs hnodes w.facts w.baseSpecs w.rounds hbase hrounds hlen
  have hSums := fun sid hlt => checkSumList_sound hg hF hK w.sumsR 0 w.sumSpecs hsums sid (Nat.zero_le _) (by simpa using hlt)
  have hUps := fun uid hlt => checkUpList_sound hg hF hK w.upsR 0 w.upSpecs hups uid (Nat.zero_le _) (by simpa using hlt)
  have hAncs := fun aid hlt => checkAncList_sound hg hF hK w.ancsR 0 w.ancSpecs hancs aid (Nat.zero_le _) (by simpa using hlt)
  have hAdjs := fun jid hlt => checkAdjList_sound hn haffs hnodes hK w.adjsR 0 w.adjSpecs hadjs jid (Nat.zero_le _) (by simpa using hlt)
  have hNz : ∀ row ∈ rows, ∀ col, rowOf row col % GOLDILOCKS_P_NAT ≠ 0 →
      (BoolAnalysis.build cv.nodes cv.zeros affs).zeroVars.contains col = false := by
    intro row hrm col hcol
    rcases hRows with rfl | hMR
    · cases hrm
    · exact zeroVars_contains_false_of_multiRowsOk hNodes hCap hAffWit hNW hZeros rows hMR hrm hcol
  have hAll := checkLkBCList_sound
    (fun lk wt h => checkLkBC_sound hn haffs hF hK hSums hUps (build_varAnc_wf cv.nodes cv.zeros affs)
      hAncs hAdjs hNz lk wt h)
    c.graph.lookups.toList w.lks hlks
  refine keyCircuitHasForbiddenMemseg_false_of_body _ rfl
    (circuitHasForbiddenMemsegBody_false cv affs fun lk hlk => ?_)
  have hmap : cv.lookups.toList = c.graph.lookups.toList.map (fun l => LookupView.mk l.multiplicity l.args) := by
    simp [cv, Pinned.KeyCircuit.toAdmissionView]
  rw [hmap] at hlk
  obtain ⟨lk', hlk', rfl⟩ := List.mem_map.mp hlk
  exact hAll lk' hlk'

/-! ## Axiom Fences -/

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.keyCircuitHasForbiddenMemseg_false_of_dynWitBC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_dynWitBC

end Ix.Cert.ProgramBridge.DynamicMemsegCert
