import IxDE.AgentM.Grant
import IxDE.Infra.Spec

/-!
# `IxDE.Infra.Policy` — `CUE`-Style Semilattice Meet (`⊓`) & Pure-Lean Cedar Policy Evaluator

Implements the two formal policy engines from IxDE 0.7 §7.3 / Gate G5b:
1. **`CUE`-Style Semilattice Policy Meet (`PolicyLattice`, notation `a ⊓ b`):**
   - Canonical strictly-sorted `CanonStringSet` for region/family sets with proved
     associativity, commutativity, and idempotence of intersection (`inter_assoc`, `inter_comm`,
     `inter_idem`).
   - `PolicyLattice := top | bot | ok ValidPolicyConstraint` with kernel-proved semilattice
     laws: **`meet_assoc`**, **`meet_comm`**, **`meet_idem`**, **`meet_bot_left/right`**,
     **`meet_top_left/right`**, plus **`meet_conflict_disjoint_regions`** and
     **`meet_conflict_disjoint_families`** (`⊥` conflict detection!).
2. **Lightweight Pure-Lean Cedar-Style Policy Evaluator (`cedarEval`):**
   - Default-deny AND **`forbid` unconditionally overrides `permit`** (`cedar_forbid_overrides_permit`,
     `cedar_default_deny`).
   - `defaultIxdeCedarPolicy` explicitly blocks:
     * unencrypted EBS volumes (`defaultPolicy_forbids_unencrypted_ebs`)
     * public port-22 `0.0.0.0/0` SSH (`defaultPolicy_forbids_public_ssh_22`)
     * infinite or over-cap leases (`defaultPolicy_forbids_infinite_lease`)
     * unapproved instance families (`defaultPolicy_forbids_unapproved_family`)
     * unapproved regions, missing IMDSv2, unapproved `.orphan` deletion, and Object Lock
       on mutable Git ref prefixes.

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra

open IxDE.AgentM

/-! ## 1. Canonical Sorted String Sets (`CanonStringSet`) -/

/-- Executable lexicographic `<` on `List Nat`. -/
def lexNatLtB : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | a :: as, b :: bs =>
      if a < b then true
      else if a == b then lexNatLtB as bs
      else false
  | _, _ => false

theorem lexNatLtB_iff (xs ys : List Nat) : lexNatLtB xs ys = true ↔ lexNatLt xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [lexNatLtB, lexNatLt]
      | cons _ _ => simp [lexNatLtB, lexNatLt]
  | cons a as ih =>
      cases ys with
      | nil => simp [lexNatLtB, lexNatLt]
      | cons b bs =>
          simp only [lexNatLtB, lexNatLt]
          by_cases hlt : a < b
          · simp [hlt]
          · by_cases heq : a = b
            · subst heq
              simp [hlt, ih bs]
            · have hbeq : (a == b) = false := beq_false_of_ne heq
              simp [hlt, heq, hbeq]

private theorem map_charToNat_inj : ∀ {xs ys : List Char},
    xs.map Char.toNat = ys.map Char.toNat → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, hxy => by
      simp only [List.map_cons, List.cons.injEq] at hxy
      have hxyChar : x = y := Char.ext (UInt32.toNat_inj.mp hxy.1)
      rw [hxyChar, map_charToNat_inj hxy.2]
  | [], _ :: _, hxy => by simp at hxy
  | _ :: _, [], hxy => by simp at hxy

private theorem strKey_inj {a b : String} (h : strKey a = strKey b) : a = b := by
  have hchars : a.toList = b.toList := map_charToNat_inj h
  rw [← String.ofList_toList (s := a), ← String.ofList_toList (s := b), hchars]

private theorem lexNatLt_trichotomy : ∀ (xs ys : List Nat),
    xs = ys ∨ lexNatLt xs ys ∨ lexNatLt ys xs
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl trivial)
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | x :: xs, y :: ys =>
      if hlt : x < y then Or.inr (Or.inl (Or.inl hlt))
      else if hgt : y < x then Or.inr (Or.inr (Or.inl hgt))
      else
        have hxy : x = y := by omega
        match lexNatLt_trichotomy xs ys with
        | Or.inl heq => Or.inl (by rw [hxy, heq])
        | Or.inr (Or.inl hl) => Or.inr (Or.inl (Or.inr ⟨hxy, hl⟩))
        | Or.inr (Or.inr hr) => Or.inr (Or.inr (Or.inr ⟨hxy.symm, hr⟩))

theorem strLt_trichotomy (a b : String) :
    a = b ∨ keyLt strKey a b ∨ keyLt strKey b a := by
  rcases lexNatLt_trichotomy (strKey a) (strKey b) with heq | hlt | hgt
  · exact Or.inl (strKey_inj heq)
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr hgt)

/-- Strictly sorted, duplicate-free set of strings (canonical normal form). -/
structure CanonStringSet where
  items  : List String
  sorted : StrictlySorted (keyLt strKey) items

instance : DecidableEq CanonStringSet := fun a b =>
  match decEq a.items b.items with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg CanonStringSet.items heq))

instance : BEq CanonStringSet where
  beq a b := a.items == b.items

instance : Repr CanonStringSet where
  reprPrec s p := reprPrec s.items p

namespace CanonStringSet

def empty : CanonStringSet := ⟨[], trivial⟩

def isEmpty (s : CanonStringSet) : Bool := s.items.isEmpty

def mem (s : CanonStringSet) (x : String) : Bool := s.items.contains x

private theorem strictlySorted_filter {xs : List String} (p : String → Bool)
    (hs : StrictlySorted (keyLt strKey) xs) :
    StrictlySorted (keyLt strKey) (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
      simp only [List.filter_cons]
      split
      · refine ⟨?_, ih hs.2⟩
        intro y hy
        exact hs.1 y (List.mem_filter.mp hy).1
      · exact ih hs.2

/-- Set intersection preserving strict sortedness. -/
def inter (a b : CanonStringSet) : CanonStringSet :=
  ⟨a.items.filter (fun x => b.items.contains x), strictlySorted_filter _ a.sorted⟩

theorem ext {a b : CanonStringSet}
    (h : ∀ x, x ∈ a.items ↔ x ∈ b.items) : a = b := by
  cases a with | mk xs hxs =>
  cases b with | mk ys hys =>
  congr 1
  exact strictlySorted_ext (keyLt_irrefl strKey) (keyLt_trans strKey) hxs hys
    (fun x hx => (h x).mp hx) (fun y hy => (h y).mpr hy)

theorem mem_inter_iff (a b : CanonStringSet) (x : String) :
    x ∈ (a.inter b).items ↔ x ∈ a.items ∧ x ∈ b.items := by
  simp [inter, List.mem_filter]

theorem inter_comm (a b : CanonStringSet) : a.inter b = b.inter a :=
  ext fun x => by simp only [mem_inter_iff, and_comm]

theorem inter_assoc (a b c : CanonStringSet) :
    (a.inter b).inter c = a.inter (b.inter c) :=
  ext fun x => by simp only [mem_inter_iff, and_assoc]

theorem inter_idem (a : CanonStringSet) : a.inter a = a :=
  ext fun x => by simp only [mem_inter_iff, and_self]

private def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if lexNatLtB (strKey x) (strKey y) then x :: y :: ys
      else y :: insertSorted x ys

private theorem mem_insertSorted (x : String) (xs : List String) (z : String) :
    z ∈ insertSorted x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
      unfold insertSorted
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        split
        · simp [List.mem_cons]
        · simp only [List.mem_cons, ih]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)

private theorem insertSorted_sorted (x : String) {xs : List String}
    (hs : StrictlySorted (keyLt strKey) xs) :
    StrictlySorted (keyLt strKey) (insertSorted x xs) := by
  induction xs with
  | nil =>
      simp only [insertSorted]
      exact ⟨fun _ h => (by cases h), trivial⟩
  | cons y ys ih =>
      unfold insertSorted
      by_cases hxy : x = y
      · subst hxy
        simpa [beq_self_eq_true] using hs
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hltB
          have hlt : keyLt strKey x y := (lexNatLtB_iff _ _).mp hltB
          refine ⟨?_, hs⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hlt
          · exact keyLt_trans strKey hlt (hs.1 z hzy)
        · rename_i hnotLtB
          have hgt : keyLt strKey y x := by
            rcases strLt_trichotomy x y with heq | hlt | hgt
            · exact absurd heq hxy
            · exact absurd ((lexNatLtB_iff _ _).mpr hlt) hnotLtB
            · exact hgt
          refine ⟨?_, ih hs.2⟩
          intro z hz
          rcases (mem_insertSorted x ys z).mp hz with rfl | hzy
          · exact hgt
          · exact hs.1 z hzy

/-- Construct a canonical `CanonStringSet` from any arbitrary `List String`. -/
def ofList (xs : List String) : CanonStringSet :=
  xs.foldl (fun acc s => ⟨insertSorted s acc.items, insertSorted_sorted s acc.sorted⟩) empty

theorem mem_ofList_iff (xs : List String) (z : String) :
    z ∈ (ofList xs).items ↔ z ∈ xs := by
  unfold ofList
  have aux : ∀ (acc : CanonStringSet) (ys : List String),
      z ∈ (ys.foldl (fun a s => ⟨insertSorted s a.items, insertSorted_sorted s a.sorted⟩) acc).items ↔
        z ∈ acc.items ∨ z ∈ ys := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y rest ih =>
        simp only [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
  simpa [empty] using aux empty xs

end CanonStringSet

/-! ## 2. `CUE`-Style Semilattice Policy Meet (`⊓`) & `⊥` Conflict Detection -/

inductive DomainSet where
  | any
  | only (items : CanonStringSet)
  deriving BEq, DecidableEq, Repr

namespace DomainSet

def inter : DomainSet → DomainSet → DomainSet
  | .any, d => d
  | d, .any => d
  | .only a, .only b => .only (a.inter b)

def isEmpty : DomainSet → Bool
  | .any => false
  | .only s => s.isEmpty

theorem inter_comm (a b : DomainSet) : a.inter b = b.inter a := by
  cases a <;> cases b <;> simp [inter, CanonStringSet.inter_comm]

theorem inter_assoc (a b c : DomainSet) : (a.inter b).inter c = a.inter (b.inter c) := by
  cases a <;> cases b <;> cases c <;> simp [inter, CanonStringSet.inter_assoc]

theorem inter_idem (a : DomainSet) : a.inter a = a := by
  cases a <;> simp [inter, CanonStringSet.inter_idem]

theorem isEmpty_inter_of_left {a b : DomainSet} (h : a.isEmpty = true) :
    (a.inter b).isEmpty = true := by
  cases a with
  | any => cases h
  | only sa =>
      cases b with
      | any => exact h
      | only sb =>
          have hnil : sa.items = [] := List.isEmpty_iff.mp h
          simp [inter, isEmpty, CanonStringSet.isEmpty, CanonStringSet.inter, hnil]

theorem isEmpty_inter_of_right {a b : DomainSet} (h : b.isEmpty = true) :
    (a.inter b).isEmpty = true := by
  rw [inter_comm]
  exact isEmpty_inter_of_left h

end DomainSet

structure PolicyConstraint where
  maxSpendCents       : UInt64
  maxLeaseSeconds     : UInt64
  allowedRegions      : DomainSet
  allowedFamilies     : DomainSet
  requireEncryptedEbs : Bool
  forbidPublicSsh     : Bool
  requireImdsV2       : Bool
  requireFiniteLease  : Bool
  allowOrphanDeletion : Bool
  deriving BEq, DecidableEq, Repr

namespace PolicyConstraint

/-- True iff the constraint is unsatisfiable (`0` budget, `0` lease, or empty allowed set). -/
def isConflict (c : PolicyConstraint) : Bool :=
  c.maxSpendCents == 0 ||
  c.maxLeaseSeconds == 0 ||
  c.allowedRegions.isEmpty ||
  c.allowedFamilies.isEmpty

/-- Componentwise unification of two constraints (before conflict normalization). -/
def rawMeet (a b : PolicyConstraint) : PolicyConstraint :=
  { maxSpendCents       := min a.maxSpendCents b.maxSpendCents
    maxLeaseSeconds     := min a.maxLeaseSeconds b.maxLeaseSeconds
    allowedRegions      := a.allowedRegions.inter b.allowedRegions
    allowedFamilies     := a.allowedFamilies.inter b.allowedFamilies
    requireEncryptedEbs := a.requireEncryptedEbs || b.requireEncryptedEbs
    forbidPublicSsh     := a.forbidPublicSsh || b.forbidPublicSsh
    requireImdsV2       := a.requireImdsV2 || b.requireImdsV2
    requireFiniteLease  := a.requireFiniteLease || b.requireFiniteLease
    allowOrphanDeletion := a.allowOrphanDeletion && b.allowOrphanDeletion }

private theorem min_u64_comm (x y : UInt64) : min x y = min y x := by
  simp only [min]
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x
  · simp [UInt64.le_antisymm h1 h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso
    have hlt : ¬ (x.toNat ≤ y.toNat) := fun h => h1 (UInt64.le_iff_toNat_le.mpr h)
    have hgt : ¬ (y.toNat ≤ x.toNat) := fun h => h2 (UInt64.le_iff_toNat_le.mpr h)
    omega

private theorem min_u64_assoc (x y z : UInt64) : min (min x y) z = min x (min y z) := by
  apply UInt64.toNat_inj.mp
  have toNat_min : ∀ a b : UInt64, (min a b).toNat = min a.toNat b.toNat := by
    intro a b
    simp only [min]
    by_cases h : a ≤ b
    · have hn : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp h
      simp [h, hn]
    · have hn : ¬ (a.toNat ≤ b.toNat) := fun h' => h (UInt64.le_iff_toNat_le.mpr h')
      simp [h, hn]
  simp only [toNat_min, Nat.min_assoc]

private theorem min_u64_idem (x : UInt64) : min x x = x := by
  simp [min]

theorem rawMeet_comm (a b : PolicyConstraint) : a.rawMeet b = b.rawMeet a := by
  cases a; cases b
  simp only [rawMeet, min_u64_comm, DomainSet.inter_comm, Bool.or_comm, Bool.and_comm]

theorem rawMeet_assoc (a b c : PolicyConstraint) :
    (a.rawMeet b).rawMeet c = a.rawMeet (b.rawMeet c) := by
  cases a; cases b; cases c
  simp only [rawMeet, min_u64_assoc, DomainSet.inter_assoc, Bool.or_assoc, Bool.and_assoc]

theorem rawMeet_idem (a : PolicyConstraint) : a.rawMeet a = a := by
  cases a
  simp only [rawMeet, min_u64_idem, DomainSet.inter_idem, Bool.or_self, Bool.and_self]

theorem isConflict_rawMeet_of_left {a b : PolicyConstraint} (h : a.isConflict = true) :
    (a.rawMeet b).isConflict = true := by
  simp only [isConflict, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ((hs | hl) | hr) | hf
  · left; left; left
    have h0 : min a.maxSpendCents b.maxSpendCents = 0 := by
      rw [hs]; simp [min, UInt64.le_iff_toNat_le]
    exact h0
  · left; left; right
    have h0 : min a.maxLeaseSeconds b.maxLeaseSeconds = 0 := by
      rw [hl]; simp [min, UInt64.le_iff_toNat_le]
    exact h0
  · left; right; exact DomainSet.isEmpty_inter_of_left hr
  · right; exact DomainSet.isEmpty_inter_of_left hf

theorem isConflict_rawMeet_of_right {a b : PolicyConstraint} (h : b.isConflict = true) :
    (a.rawMeet b).isConflict = true := by
  rw [rawMeet_comm]
  exact isConflict_rawMeet_of_left h

end PolicyConstraint

/-- Bounded `CUE`-style policy semilattice (`⊤` unconstrained, `⊥` conflict, `.ok c` valid). -/
inductive PolicyLattice where
  | top
  | bot
  | ok (c : PolicyConstraint) (valid : c.isConflict = false)
  deriving DecidableEq

namespace PolicyLattice

/-- Smart constructor normalizing conflicting constraints immediately to `⊥`. -/
def ofConstraint (c : PolicyConstraint) : PolicyLattice :=
  if h : c.isConflict = false then .ok c h else .bot

/-- Lift an `InfraCostPolicy` into `PolicyLattice`. -/
def ofCostPolicy (p : InfraCostPolicy) (allowOrphan : Bool := false) : PolicyLattice :=
  ofConstraint {
    maxSpendCents := p.maxSpendCents
    maxLeaseSeconds := p.maxLeaseSeconds
    allowedRegions := .only (CanonStringSet.ofList p.allowedRegions)
    allowedFamilies := .only (CanonStringSet.ofList p.allowedFamilies)
    requireEncryptedEbs := p.requireEncryptedEbs
    forbidPublicSsh := p.forbidPublicSsh
    requireImdsV2 := p.requireImdsV2
    requireFiniteLease := p.requireFiniteLease
    allowOrphanDeletion := allowOrphan
  }

/-- Semilattice meet `a ⊓ b` with static `⊥` conflict detection. -/
def meet : PolicyLattice → PolicyLattice → PolicyLattice
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, x => x
  | x, .top => x
  | .ok a _, .ok b _ => ofConstraint (a.rawMeet b)

infixl:70 " ⊓ " => PolicyLattice.meet

theorem meet_bot_left (a : PolicyLattice) : .bot ⊓ a = .bot := rfl

theorem meet_bot_right (a : PolicyLattice) : a ⊓ .bot = .bot := by
  cases a <;> rfl

theorem meet_top_left (a : PolicyLattice) : .top ⊓ a = a := by
  cases a <;> rfl

theorem meet_top_right (a : PolicyLattice) : a ⊓ .top = a := by
  cases a <;> rfl

/-- **Semilattice commutativity:** `a ⊓ b = b ⊓ a`. -/
theorem meet_comm (a b : PolicyLattice) : a ⊓ b = b ⊓ a := by
  cases a <;> cases b <;> simp [meet, PolicyConstraint.rawMeet_comm]

/-- **Semilattice idempotence:** `a ⊓ a = a`. -/
theorem meet_idem (a : PolicyLattice) : a ⊓ a = a := by
  cases a with
  | top => rfl
  | bot => rfl
  | ok c hv =>
      simp only [meet, ofConstraint, PolicyConstraint.rawMeet_idem, hv, ↓reduceDIte]

/-- **Semilattice associativity:** `(a ⊓ b) ⊓ c = a ⊓ (b ⊓ c)`. -/
theorem meet_assoc (a b c : PolicyLattice) : (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c) := by
  cases a with
  | bot => rfl
  | top => simp [meet_top_left]
  | ok ca ha =>
    cases b with
    | bot => simp [meet_bot_left, meet_bot_right]
    | top => simp [meet_top_left, meet_top_right]
    | ok cb hb =>
      cases c with
      | bot => simp [meet_bot_right]
      | top => simp [meet_top_right]
      | ok cc hc =>
        have bool_eq_true : ∀ b : Bool, b ≠ false → b = true := by decide
        simp only [meet, ofConstraint]
        by_cases hab : (ca.rawMeet cb).isConflict = false
        · by_cases hbc : (cb.rawMeet cc).isConflict = false
          · simp only [hab, hbc, ↓reduceDIte, PolicyConstraint.rawMeet_assoc]
          · have hbcTrue : (cb.rawMeet cc).isConflict = true := bool_eq_true _ hbc
            have habcTrue : ((ca.rawMeet cb).rawMeet cc).isConflict = true := by
              rw [PolicyConstraint.rawMeet_assoc]
              exact PolicyConstraint.isConflict_rawMeet_of_right hbcTrue
            simp [hab, hbc, habcTrue]
        · have habTrue : (ca.rawMeet cb).isConflict = true := bool_eq_true _ hab
          have habcTrue : (ca.rawMeet (cb.rawMeet cc)).isConflict = true := by
            rw [← PolicyConstraint.rawMeet_assoc]
            exact PolicyConstraint.isConflict_rawMeet_of_left habTrue
          by_cases hbc : (cb.rawMeet cc).isConflict = false
          · simp [hab, hbc, habcTrue]
          · simp [hab, hbc]

/-- **Conflict detection on disjoint regions:** unifying policies with disjoint allowed regions
    always evaluates to `⊥`! -/
theorem meet_conflict_disjoint_regions (a b : PolicyConstraint)
    (ha : a.isConflict = false) (hb : b.isConflict = false)
    (ra rb : CanonStringSet)
    (hra : a.allowedRegions = .only ra) (hrb : b.allowedRegions = .only rb)
    (hdisj : ∀ r, r ∈ ra.items → r ∉ rb.items) :
    PolicyLattice.ok a ha ⊓ PolicyLattice.ok b hb = .bot := by
  have hempty : (ra.inter rb).isEmpty = true := by
    apply List.isEmpty_iff.mpr
    cases hi : (ra.inter rb).items with
    | nil => rfl
    | cons x _ =>
        have hmem : x ∈ (ra.inter rb).items := by rw [hi]; simp
        have ⟨h1, h2⟩ := (CanonStringSet.mem_inter_iff ra rb x).mp hmem
        exact absurd h2 (hdisj x h1)
  have hconf : (a.rawMeet b).isConflict = true := by
    simp [PolicyConstraint.isConflict, PolicyConstraint.rawMeet, hra, hrb,
      DomainSet.inter, DomainSet.isEmpty, hempty]
  simp [meet, ofConstraint, hconf]

/-- **Conflict detection on disjoint instance families:** unifying policies with disjoint
    allowed families always evaluates to `⊥`! -/
theorem meet_conflict_disjoint_families (a b : PolicyConstraint)
    (ha : a.isConflict = false) (hb : b.isConflict = false)
    (fa fb : CanonStringSet)
    (hfa : a.allowedFamilies = .only fa) (hfb : b.allowedFamilies = .only fb)
    (hdisj : ∀ f, f ∈ fa.items → f ∉ fb.items) :
    PolicyLattice.ok a ha ⊓ PolicyLattice.ok b hb = .bot := by
  have hempty : (fa.inter fb).isEmpty = true := by
    apply List.isEmpty_iff.mpr
    cases hi : (fa.inter fb).items with
    | nil => rfl
    | cons x _ =>
        have hmem : x ∈ (fa.inter fb).items := by rw [hi]; simp
        have ⟨h1, h2⟩ := (CanonStringSet.mem_inter_iff fa fb x).mp hmem
        exact absurd h2 (hdisj x h1)
  have hconf : (a.rawMeet b).isConflict = true := by
    simp [PolicyConstraint.isConflict, PolicyConstraint.rawMeet, hfa, hfb,
      DomainSet.inter, DomainSet.isEmpty, hempty]
  simp [meet, ofConstraint, hconf]

end PolicyLattice

/-! ## 3. Lightweight Pure-Lean Cedar-Style Policy Evaluator (`forbid` Overrides `permit`) -/

inductive CedarEffect where
  | permit
  | forbid
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Operation kind evaluated by Cedar so stop-lane exemption is strictly confined
    to teardown / read-only operations and can NEVER bypass security/budget forbids
    on provisioning requests (P2-13). -/
inductive InfraOpKind where
  | provision
  | stop
  | terminate
  | readOnly
  deriving BEq, DecidableEq, Repr, Inhabited

def InfraOpKind.isTeardownOrReadOnly : InfraOpKind → Bool
  | .provision => false
  | .stop => true
  | .terminate => true
  | .readOnly => true

/-- Authorization request evaluated by the Cedar-style policy engine. -/
structure InfraAuthRequest where
  opKind         : InfraOpKind := .provision
  fleet?         : Option InfraFleetSpec := none
  storage?       : Option InfraStorageSpec := none
  estimatedCents : UInt64 := 0
  isStopLane     : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

inductive CedarCond where
  | always
  | isStopLane
  | ebsUnencrypted
  | publicSshPort22
  | infiniteOrExcessLease (maxLeaseSec : UInt64)
  | unapprovedFamily (allowed : List String)
  | unapprovedRegion (allowed : List String)
  | missingImdsV2
  | unapprovedOrphan
  | mutableGitObjectLock
  | spendExceeds (maxSpendCents : UInt64)
  | and (c₁ c₂ : CedarCond)
  | or (c₁ c₂ : CedarCond)
  | not (c : CedarCond)
  deriving BEq, DecidableEq, Repr

def CedarCond.eval (req : InfraAuthRequest) : CedarCond → Bool
  | .always => true
  | .isStopLane => req.isStopLane && req.opKind.isTeardownOrReadOnly
  | .ebsUnencrypted =>
      let fleetBad := match req.fleet? with
        | some f => !f.ebs.encrypted
        | none => false
      let storageBad := match req.storage? with
        | some s => !s.encrypted
        | none => false
      fleetBad || storageBad
  | .publicSshPort22 =>
      match req.fleet? with
      | some f => decide (f.accessMode = .sshPublicPort22)
      | none => false
  | .infiniteOrExcessLease maxSec =>
      match req.fleet? with
      | some f => f.leaseTtlSeconds == 0 || f.leaseTtlSeconds > maxSec
      | none => false
  | .unapprovedFamily allowed =>
      match req.fleet? with
      | some f => !allowed.contains f.instanceFamily
      | none => false
  | .unapprovedRegion allowed =>
      let fleetBad := match req.fleet? with
        | some f => !allowed.contains f.region
        | none => false
      let storageBad := match req.storage? with
        | some s => !allowed.contains s.region
        | none => false
      fleetBad || storageBad
  | .missingImdsV2 =>
      match req.fleet? with
      | some f => !f.imdsV2Required
      | none => false
  | .unapprovedOrphan =>
      let fleetBad := match req.fleet? with
        | some f => f.deletionPolicy == .orphan && !f.orphanApproved
        | none => false
      let storageBad := match req.storage? with
        | some s => s.deletionPolicy == .orphan && !s.orphanApproved
        | none => false
      fleetBad || storageBad
  | .mutableGitObjectLock =>
      match req.storage? with
      | some s => s.isMutableGitRefPrefix && s.objectLockEnabled
      | none => false
  | .spendExceeds cap => req.estimatedCents > cap
  | .and c₁ c₂ => c₁.eval req && c₂.eval req
  | .or c₁ c₂ => c₁.eval req || c₂.eval req
  | .not c => !(c.eval req)

structure CedarRule where
  id     : String
  effect : CedarEffect
  cond   : CedarCond
  deriving BEq, DecidableEq, Repr

inductive CedarDecision where
  | allow
  | deny (reasons : List String)
  deriving BEq, DecidableEq, Repr

/-- Cedar evaluation semantics:
    - Default-deny (at least one `.permit` rule must match)
    - **`forbid` unconditionally overrides `permit`** (if ANY `.forbid` rule matches, deny!). -/
def cedarEval (rules : List CedarRule) (req : InfraAuthRequest) : CedarDecision :=
  let forbids := rules.filterMap fun r =>
    if decide (r.effect = .forbid) && r.cond.eval req then some r.id else none
  if !forbids.isEmpty then
    .deny forbids
  else
    let permitted := rules.any fun r => decide (r.effect = .permit) && r.cond.eval req
    if permitted then .allow else .deny ["default-deny:no-matching-permit"]

/-- **Headline Cedar theorem (`forbid` overrides `permit`)**: if ANY `.forbid` rule in `rules`
    matches `req`, `cedarEval rules req` NEVER returns `.allow`, no matter what `.permit` rules exist! -/
theorem cedar_forbid_overrides_permit (rules : List CedarRule) (req : InfraAuthRequest)
    (r : CedarRule) (hmem : r ∈ rules) (hforb : r.effect = .forbid)
    (hmatch : r.cond.eval req = true) :
    cedarEval rules req ≠ .allow := by
  unfold cedarEval
  have hmemF : r.id ∈ rules.filterMap (fun x =>
      if decide (x.effect = .forbid) && x.cond.eval req then some x.id else none) := by
    apply List.mem_filterMap.mpr
    exact ⟨r, hmem, by simp [hforb, hmatch]⟩
  have hne : (rules.filterMap (fun x =>
      if decide (x.effect = .forbid) && x.cond.eval req then some x.id else none)).isEmpty = false := by
    cases hf : rules.filterMap (fun x =>
        if decide (x.effect = .forbid) && x.cond.eval req then some x.id else none) with
    | nil => rw [hf] at hmemF; cases hmemF
    | cons _ _ => rfl
  dsimp only
  rw [hne]
  simp

/-- **Cedar default-deny theorem**: if no `.permit` rule matches, `cedarEval` never returns `.allow`. -/
theorem cedar_default_deny (rules : List CedarRule) (req : InfraAuthRequest)
    (hno : ∀ r ∈ rules, r.effect = .permit → r.cond.eval req = false) :
    cedarEval rules req ≠ .allow := by
  unfold cedarEval
  dsimp only
  split
  · intro h; cases h
  · have hperm : rules.any (fun r => decide (r.effect = .permit) && r.cond.eval req) = false := by
      cases ha : rules.any (fun r => decide (r.effect = .permit) && r.cond.eval req) with
      | false => rfl
      | true =>
        exfalso
        have ⟨r, hr, hmatch⟩ := List.any_eq_true.mp ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
        have := hno r hr hmatch.1
        rw [this] at hmatch
        exact absurd hmatch.2 (by decide)
    rw [hperm]
    simp

/-- Canonical IxDE 0.7 Cedar policy derived from `InfraCostPolicy`:
    permits authorized infra requests, while explicitly **forbidding** unencrypted EBS,
    port-22 `0.0.0.0/0` SSH, infinite/excess leases, unapproved instance families/regions,
    missing IMDSv2, unapproved `.orphan` deletion, Object Lock on mutable Git refs, and
    overspending (while exempting reserved `Stop`-lane termination from budget forbids). -/
def defaultIxdeCedarPolicy (pol : InfraCostPolicy) : List CedarRule := [
  { id := "permit-authorized-infra", effect := .permit, cond := .always },
  { id := "forbid-unencrypted-ebs", effect := .forbid,
    cond := .and (.not .isStopLane) .ebsUnencrypted },
  { id := "forbid-public-ssh-port-22", effect := .forbid,
    cond := .and (.not .isStopLane) .publicSshPort22 },
  { id := "forbid-infinite-or-excess-lease", effect := .forbid,
    cond := .and (.not .isStopLane) (.infiniteOrExcessLease pol.maxLeaseSeconds) },
  { id := "forbid-unapproved-family", effect := .forbid,
    cond := .and (.not .isStopLane) (.unapprovedFamily pol.allowedFamilies) },
  { id := "forbid-unapproved-region", effect := .forbid,
    cond := .and (.not .isStopLane) (.unapprovedRegion pol.allowedRegions) },
  { id := "forbid-missing-imdsv2", effect := .forbid,
    cond := .and (.not .isStopLane) .missingImdsV2 },
  { id := "forbid-unapproved-orphan", effect := .forbid,
    cond := .and (.not .isStopLane) .unapprovedOrphan },
  { id := "forbid-mutable-git-object-lock", effect := .forbid,
    cond := .and (.not .isStopLane) .mutableGitObjectLock },
  { id := "forbid-over-spend-cap", effect := .forbid,
    cond := .and (.not .isStopLane) (.spendExceeds pol.maxSpendCents) }
]

theorem defaultPolicy_forbids_unencrypted_ebs (pol : InfraCostPolicy)
    (spec : InfraFleetSpec) (est : UInt64) (hunenc : spec.ebs.encrypted = false) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { fleet? := some spec, estimatedCents := est, isStopLane := false } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-unencrypted-ebs", effect := .forbid,
      cond := .and (.not .isStopLane) .ebsUnencrypted }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp [CedarCond.eval, hunenc]

theorem defaultPolicy_forbids_public_ssh_22 (pol : InfraCostPolicy)
    (spec : InfraFleetSpec) (est : UInt64) (hssh : spec.accessMode = .sshPublicPort22) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { fleet? := some spec, estimatedCents := est, isStopLane := false } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-public-ssh-port-22", effect := .forbid,
      cond := .and (.not .isStopLane) .publicSshPort22 }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp [CedarCond.eval, hssh]

theorem defaultPolicy_forbids_infinite_lease (pol : InfraCostPolicy)
    (spec : InfraFleetSpec) (est : UInt64) (hinf : spec.leaseTtlSeconds = 0) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { fleet? := some spec, estimatedCents := est, isStopLane := false } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-infinite-or-excess-lease", effect := .forbid,
      cond := .and (.not .isStopLane) (.infiniteOrExcessLease pol.maxLeaseSeconds) }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp [CedarCond.eval, hinf]

theorem defaultPolicy_forbids_unapproved_family (pol : InfraCostPolicy)
    (spec : InfraFleetSpec) (est : UInt64)
    (hunapp : pol.allowedFamilies.contains spec.instanceFamily = false) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { fleet? := some spec, estimatedCents := est, isStopLane := false } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-unapproved-family", effect := .forbid,
      cond := .and (.not .isStopLane) (.unapprovedFamily pol.allowedFamilies) }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp only [CedarCond.eval, hunapp, Bool.false_and, Bool.not_false, Bool.and_true]

/-- Reserved `Stop`-lane teardown/read-only requests (e.g. emergency termination of a
    runaway box) are NEVER blocked by `defaultIxdeCedarPolicy`, even when estimated spend
    exceeds `maxSpendCents`! Provisioning requests cannot spoof `isStopLane := true`. -/
theorem defaultPolicy_allows_stop_lane (pol : InfraCostPolicy) (req : InfraAuthRequest)
    (hstop : req.isStopLane = true) (hop : req.opKind.isTeardownOrReadOnly = true) :
    cedarEval (defaultIxdeCedarPolicy pol) req = .allow := by
  simp [cedarEval, defaultIxdeCedarPolicy, CedarCond.eval, hstop, hop]

/-- P1-10: Unencrypted `storage?` is NEVER masked when `fleet?` is `some`! -/
theorem defaultPolicy_forbids_unencrypted_storage_with_fleet (pol : InfraCostPolicy)
    (f : InfraFleetSpec) (s : InfraStorageSpec) (est : UInt64)
    (hunenc : s.encrypted = false) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { opKind := .provision, fleet? := some f, storage? := some s,
        estimatedCents := est, isStopLane := false } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-unencrypted-ebs", effect := .forbid,
      cond := .and (.not .isStopLane) .ebsUnencrypted }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp [CedarCond.eval, hunenc]

/-- P1-10: Out-of-region `storage?` is NEVER masked when `fleet?` is `some`! -/
theorem defaultPolicy_forbids_unapproved_storage_region_with_fleet (pol : InfraCostPolicy)
    (f : InfraFleetSpec) (s : InfraStorageSpec) (est : UInt64)
    (hunapp : pol.allowedRegions.contains s.region = false) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { opKind := .provision, fleet? := some f, storage? := some s,
        estimatedCents := est, isStopLane := false } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-unapproved-region", effect := .forbid,
      cond := .and (.not .isStopLane) (.unapprovedRegion pol.allowedRegions) }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp only [CedarCond.eval, hunapp, Bool.false_and, Bool.not_false, Bool.or_true, Bool.and_true]

/-- P2-13: Setting `isStopLane := true` on a `.provision` request CANNOT bypass Cedar forbids! -/
theorem defaultPolicy_forbids_provision_stop_lane_spoof (pol : InfraCostPolicy)
    (spec : InfraFleetSpec) (est : UInt64) (hssh : spec.accessMode = .sshPublicPort22) :
    cedarEval (defaultIxdeCedarPolicy pol)
      { opKind := .provision, fleet? := some spec, estimatedCents := est,
        isStopLane := true } ≠ .allow := by
  apply cedar_forbid_overrides_permit _ _
    { id := "forbid-public-ssh-port-22", effect := .forbid,
      cond := .and (.not .isStopLane) .publicSshPort22 }
  · simp [defaultIxdeCedarPolicy]
  · rfl
  · simp [CedarCond.eval, InfraOpKind.isTeardownOrReadOnly, hssh]

end IxDE.Infra
