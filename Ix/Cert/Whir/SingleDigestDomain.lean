import Ix.Cert.Whir.SingleDigestWhirEnvelope
import CryptixProofs.CertiFRI.P3.DigestCard
import Mathlib.Data.Set.Card.Arithmetic

/-! # A fixed finite query domain for a family of verifier jobs

The address set is the union of the entire query trees, including all
continuations for every possible digest. A site carries its original
initialized state and complete message. No oracle table, execution log
or byte-length cutoff enters the construction.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Domain

open Cryptix.CertiFRI.P3 (Digest64 card_digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)

variable {α ι : Type}

/-- All potential inputs, including branches where a repeated request
receives different answers. This over-approximates runs on fixed tables. -/
def inputs : Job α → _root_.Set Input
  | .pure _ => ∅
  | .queryBind x k => insert x (⋃ d, inputs (k d))

theorem inputs_finite (job : Job α) : (inputs job).Finite := by
  induction job with
  | pure _ => exact _root_.Set.finite_empty
  | queryBind x k ih =>
    rw [inputs]
    exact (_root_.Set.finite_iUnion ih).insert x

/-- A counting bound on the entire tree, independent of the oracle.
Shared addresses in different branches count only once in `inputs`. -/
def treeLimit : Nat → Nat
  | 0 => 0
  | n+1 => (2 ^ 512) * treeLimit n + 1

theorem inputs_bound {job : Job α} {n : Nat} (bound : job.QueryBound n) :
    (inputs job).ncard ≤ treeLimit n := by
  induction job generalizing n with
  | pure _ => simp [inputs]
  | queryBind x k ih =>
    cases n with
    | zero => cases bound
    | succ n =>
      rw [inputs, treeLimit]
      refine (_root_.Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (_root_.Set.ncard_iUnion_le_of_fintype _).trans ?_
      calc
        _ ≤ ∑ _ : Digest64, treeLimit n :=
          Finset.sum_le_sum fun d _ => ih d (bound d)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_digest64]

/-- Restrict only the address type. In particular, the answer remains a
single digest and there is no default or fallback address. -/
abbrev Restricted (S : _root_.Set Input) (α : Type) :=
  OracleComp (fun _ : S => Digest64) α

def restrict (S : _root_.Set Input) : (job : Job α) → inputs job ⊆ S → Restricted S α
  | .pure v, _ => .pure v
  | .queryBind x k, h =>
    .queryBind ⟨x, h (_root_.Set.mem_insert x _)⟩ fun d =>
      restrict S (k d) (fun _ mem => h (_root_.Set.mem_insert_of_mem x (_root_.Set.mem_iUnion.mpr ⟨d, mem⟩)))

def embed (S : _root_.Set Input) : S ↪ Input :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Embed each request into the original byte-address space. -/
def lift {S : _root_.Set Input} (job : Restricted S α) : Job α :=
  job.mapQueries (embed S) (fun _ answer => answer)

/-- The two programs have identical query trees after relabeling,
including all adaptive branches and the order of repeated reads. -/
theorem lift_restrict (S : _root_.Set Input) (job : Job α) (h : inputs job ⊆ S) :
    lift (restrict S job h) = job := by
  induction job with
  | pure _ => rfl
  | queryBind x k ih =>
    rw [restrict, lift, OracleComp.mapQueries]
    congr 1
    funext d
    exact ih d _

theorem restrict_bound (S : _root_.Set Input) {job : Job α} (h : inputs job ⊆ S) {n : Nat} :
    (restrict S job h).QueryBound n ↔ job.QueryBound n := by
  constructor
  · intro bound
    rw [← lift_restrict S job h]
    exact OracleComp.queryBound_mapQueries _ _ _ _ bound
  · intro bound
    induction job generalizing n with
    | pure _ => exact OracleComp.queryBound_pure _ _
    | queryBind x k ih =>
      cases n with
      | zero => cases bound
      | succ n => exact fun d => ih d _ (bound d)

theorem restrict_run (S : _root_.Set Input) (job : Job α) (h : inputs job ⊆ S) (H : Oracle) :
    (restrict S job h).run (fun x => H (embed S x)) = job.run H := by
  have eq := congrArg (fun j : Job α => j.run H) (lift_restrict S job h)
  simp only [lift, OracleComp.run_mapQueries] at eq
  exact eq

theorem query_mem {x q : Input} {k : Digest64 → Job α} :
    x ∈ inputs (OracleComp.queryBind q k) ↔ x = q ∨ ∃ d, x ∈ inputs (k d) := by
  rw [inputs, _root_.Set.mem_insert_iff, _root_.Set.mem_iUnion]

theorem calls_mem (H : Oracle) (job : Job α) :
    ∀ e ∈ calls H job, e.1 ∈ inputs job := by
  induction job with
  | pure _ => simp [calls]
  | queryBind x k ih =>
    intro e mem
    rw [query_mem]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl rfl
    · exact .inr ⟨H x, ih _ _ rest⟩

def trace {S : _root_.Set Input} (H : S → Digest64) : Restricted S α → List (S × Digest64)
  | .pure _ => []
  | .queryBind x k => (x, H x) :: trace H (k (H x))

theorem trace_lift {S : _root_.Set Input} (job : Restricted S α) (H : Oracle) :
    (trace (fun x => H (embed S x)) job).map (Prod.map (embed S) id) = calls H (lift job) := by
  induction job with
  | pure _ => rfl
  | queryBind x k ih =>
    simp only [trace, List.map_cons, Prod.map, id_eq, lift, OracleComp.mapQueries, calls]
    exact congrArg (List.cons _) (ih _)

theorem restrict_calls (S : _root_.Set Input) (job : Job α) (h : inputs job ⊆ S) (H : Oracle) :
    (trace (fun x => H (embed S x)) (restrict S job h)).map (Prod.map (embed S) id) =
      calls H job := by
  rw [trace_lift, lift_restrict]

section Family

variable {A : ι → Type} (jobs : ∀ i, Job (A i))

/-- A shared address space for a family with possibly different result
types. The definition has no table or trace parameter. -/
def union : _root_.Set Input := ⋃ i, inputs (jobs i)

theorem union_finite [Finite ι] : (union jobs).Finite :=
  _root_.Set.finite_iUnion fun i => inputs_finite (jobs i)

theorem union_bound [Fintype ι] (n : ι → Nat) (h : ∀ i, (jobs i).QueryBound (n i)) :
    (union jobs).ncard ≤ ∑ i, treeLimit (n i) :=
  (_root_.Set.ncard_iUnion_le_of_fintype _).trans
    (Finset.sum_le_sum fun i _ => inputs_bound (h i))

abbrev Site := ↥(union jobs)

noncomputable instance siteFintype [Finite ι] : Fintype (Site jobs) :=
  (union_finite jobs).fintype

def original : Site jobs ↪ Input := embed (union jobs)

theorem original_range (x : Input) :
    x ∈ _root_.Set.range (original jobs) ↔ ∃ i, x ∈ inputs (jobs i) := by
  constructor
  · rintro ⟨s, rfl⟩
    exact _root_.Set.mem_iUnion.mp s.property
  · intro mem
    exact ⟨⟨x, _root_.Set.mem_iUnion.mpr mem⟩, rfl⟩

private theorem covers_job (i : ι) : inputs (jobs i) ⊆ union jobs :=
  _root_.Set.subset_iUnion (fun j => inputs (jobs j)) i

def onSite (i : ι) : OracleComp (fun _ : Site jobs => Digest64) (A i) :=
  restrict (union jobs) (jobs i) (covers_job jobs i)

theorem onSite_lift (i : ι) :
    (onSite jobs i).mapQueries (Y' := fun _ : Input => Digest64) (original jobs)
      (fun _ answer => answer) = jobs i :=
  lift_restrict _ _ _

theorem onSite_bound (i : ι) (n : Nat) :
    (onSite jobs i).QueryBound n ↔ (jobs i).QueryBound n :=
  restrict_bound _ _

theorem onSite_run (i : ι) (H : Oracle) :
    (onSite jobs i).run (fun x => H (original jobs x)) = (jobs i).run H :=
  restrict_run _ _ _ H

theorem onSite_calls (i : ι) (H : Oracle) :
    (trace (fun x => H (original jobs x)) (onSite jobs i)).map (Prod.map (original jobs) id) =
      calls H (jobs i) :=
  restrict_calls _ _ _ H

theorem original_injective (x y : Site jobs) : original jobs x = original jobs y ↔ x = y :=
  (original jobs).injective.eq_iff

theorem site_card [Fintype ι] (n : ι → Nat) (h : ∀ i, (jobs i).QueryBound (n i)) :
    Fintype.card (Site jobs) ≤ ∑ i, treeLimit (n i) := by
  rw [← Nat.card_eq_fintype_card]
  exact union_bound jobs n h

theorem all_runs {G H : Oracle} (same : ∀ x : Site jobs, G (original jobs x) = H (original jobs x))
    (i : ι) : (jobs i).run G = (jobs i).run H := by
  rw [← onSite_run jobs i G, ← onSite_run jobs i H]
  exact congrArg (fun table => (onSite jobs i).run table) (funext same)

theorem called_site (i : ι) (H : Oracle) (e : Entry) (event : e ∈ calls H (jobs i)) :
    ∃ x : Site jobs, original jobs x = e.1 :=
  (original_range jobs e.1).mpr ⟨i, calls_mem H _ e event⟩

/-- Every table on the finite domain can be extended to a single table
that agrees on every branch of every job in the family. -/
theorem extend_table (L : Site jobs → Digest64) :
    ∃ H : Oracle, (∀ x, H (original jobs x) = L x) ∧
      ∀ i, (onSite jobs i).run L = (jobs i).run H := by
  obtain ⟨H, h⟩ := (original jobs).injective.surjective_comp_right L
  refine ⟨H, congrFun h, fun i => ?_⟩
  rw [← h]
  exact onSite_run jobs i H

end Family

/-- A request selected after seeing the first digest is included for
every possible answer, even when the branch repeats the first address. -/
theorem adaptive_pair (x y : Input) (select : Digest64 → Input) :
    y ∈ inputs (α := Digest64)
        (.queryBind x fun answer => .queryBind (select answer) .pure) ↔
      y = x ∨ ∃ d, y = select d := by
  simp only [inputs, _root_.Set.mem_insert_iff, _root_.Set.mem_iUnion,
    _root_.Set.notMem_empty, exists_false, or_false]

section Envelope

variable (key wire envelope : ι → ByteArray)

/-- The index selects an entire byte-level input triple. These jobs
can share any address, including across different presets and modes. -/
def checks (i : ι) := WHIR.verifyJob (key i) (wire i) (envelope i)

abbrev EnvelopeSite := Site (checks key wire envelope)

def check (i : ι) : OracleComp (fun _ : EnvelopeSite key wire envelope => Digest64)
    (Except String WHIR.Header) :=
  onSite (checks key wire envelope) i

theorem check_bound (i : ι) :
    (check key wire envelope i).QueryBound WHIR.verifierCost :=
  (onSite_bound (checks key wire envelope) i _).mpr (WHIR.bound_verify _ _ _)

theorem check_run (i : ι) (H : Oracle) :
    (check key wire envelope i).run (fun x => H (original (checks key wire envelope) x)) =
      verify H (key i) (wire i) (envelope i) :=
  (onSite_run (checks key wire envelope) i H).trans (WHIR.run_verify _ _ _ _)

theorem check_installed (i : ι) :
    (check key wire envelope i).run
        (fun x => concrete (original (checks key wire envelope) x)) =
      Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes (key i) (wire i) (envelope i) :=
  (onSite_run (checks key wire envelope) i concrete).trans (WHIR.run_installed _ _ _)

theorem check_calls (i : ι) (H : Oracle) :
    let input := original (checks key wire envelope)
    let log := (trace (fun x => H (input x)) (check key wire envelope i)).map (Prod.map input id)
    log = calls H (WHIR.verifyJob (key i) (wire i) (envelope i)) ∧
    Covers H (fun G => verify G (key i) (wire i) (envelope i)) log ∧
    log.length ≤ WHIR.verifierCost := by
  have same := onSite_calls (checks key wire envelope) i H
  have replay := WHIR.verify_calls H (key i) (wire i) (envelope i)
  refine ⟨same, ?_⟩
  unfold check
  rw [same]
  exact ⟨replay.1, replay.2.1⟩

theorem check_card [Fintype ι] :
    Fintype.card (EnvelopeSite key wire envelope) ≤
      Fintype.card ι * treeLimit WHIR.verifierCost := by
  have h := site_card (checks key wire envelope) (fun _ => WHIR.verifierCost)
    (fun i => WHIR.bound_verify (key i) (wire i) (envelope i))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  exact h

end Envelope

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inputs_finite

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inputs_bound

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.lift_restrict' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_restrict

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.union_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms union_finite

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms onSite_lift

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms onSite_bound

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms onSite_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms onSite_calls

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.site_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_card

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.all_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_runs

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.extend_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extend_table

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.adaptive_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_pair

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_bound

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_calls

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_card

end Ix.Cert.Whir.SingleDigest.Footprint.Domain
