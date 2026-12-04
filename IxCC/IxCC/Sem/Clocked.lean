import IxCC.Sem.Result

/-!
# Clocked semantics and their behaviours

Every executable semantics of the pipeline is a function of a clock,
`c : Nat → Result α`. This
module fixes what such a function must satisfy and what it observes:

- `ClockMono c`: an outcome other than `timeout` stays the same at every
  larger clock. This is stronger than "`ok` stays `ok`": a run that traps,
  gets stuck or runs out of a resource does so at every larger clock too.
- `behaviour c`: the outcome at any clock that does not time out, or
  `diverges` if every clock times out. Monotonicity makes it well defined
  (`behaviour_of_ne_timeout`).

`behaviour` is a Prop-level definition (it decides an unbounded
quantifier), never evaluated; the kernel evaluates only the passes. -/

namespace IxCC.Sem

namespace Result

/-- The behaviour a single outcome shows: `timeout` is read as `diverges`,
which `behaviour` justifies once every clock times out. -/
def toBehaviour {α : Type} : Result α → Behaviour α
  | ok value => .terminates value
  | timeout => .diverges
  | resource failure => .resource failure
  | trap => .trap
  | stuck => .stuck

@[simp] theorem toBehaviour_ok {α : Type} (value : α) :
    (ok value).toBehaviour = .terminates value := rfl
@[simp] theorem toBehaviour_timeout {α : Type} : (timeout : Result α).toBehaviour = .diverges := rfl
@[simp] theorem toBehaviour_resource {α : Type} (failure : Resource) :
    (resource failure : Result α).toBehaviour = .resource failure := rfl
@[simp] theorem toBehaviour_trap {α : Type} : (trap : Result α).toBehaviour = .trap := rfl
@[simp] theorem toBehaviour_stuck {α : Type} : (stuck : Result α).toBehaviour = .stuck := rfl

theorem toBehaviour_eq_diverges {α : Type} {r : Result α} :
    r.toBehaviour = .diverges ↔ r = .timeout := by
  cases r <;> simp [toBehaviour]

theorem toBehaviour_injective {α : Type} {r r' : Result α}
    (h : r.toBehaviour = r'.toBehaviour) : r = r' := by
  cases r <;> cases r' <;> simp_all [toBehaviour]

end Result

/-- Clock monotonicity: an outcome other than `timeout` is the outcome at
every larger clock. -/
def ClockMono {α : Type} (c : Nat → Result α) : Prop :=
  ∀ ⦃k k' : Nat⦄, k ≤ k' → c k ≠ .timeout → c k' = c k

namespace ClockMono

variable {α : Type} {c : Nat → Result α}

/-- Two clocks that do not time out give the same outcome. -/
theorem eq_of_ne_timeout (h : ClockMono c) {k k' : Nat}
    (hk : c k ≠ .timeout) (hk' : c k' ≠ .timeout) : c k = c k' := by
  rcases Nat.le_total k k' with hle | hle
  · exact (h hle hk).symm
  · exact h hle hk'

/-- `ok` is kept at every larger clock. -/
theorem ok (h : ClockMono c) {k k' : Nat} {value : α} (hle : k ≤ k')
    (hk : c k = .ok value) : c k' = .ok value := by
  rw [h hle (by simp [hk]), hk]

/-- A timeout at some clock is a timeout at every smaller clock. -/
theorem timeout_of_le (h : ClockMono c) {k k' : Nat} (hle : k ≤ k')
    (hk' : c k' = .timeout) : c k = .timeout := by
  refine Classical.byContradiction fun hk => ?_
  rw [h hle hk] at hk'
  exact hk hk'

/-- A constant function of the clock is monotone. -/
theorem const (r : Result α) : ClockMono (fun _ => r) := fun _ _ _ _ => rfl

end ClockMono

/-- A clocked semantics packaged with its monotonicity. -/
structure Clocked (α : Type) where
  run : Nat → Result α
  mono : ClockMono run

open Classical in
/-- The observable behaviour of a clocked semantics: the outcome at any
clock that does not time out, or `diverges` if every clock times out. -/
noncomputable def behaviour {α : Type} (c : Nat → Result α) : Behaviour α :=
  if h : ∃ k, c k ≠ .timeout then (c (Classical.choose h)).toBehaviour else .diverges

section behaviour

variable {α : Type} {c : Nat → Result α}

/-- Under monotonicity, any clock that does not time out gives the
behaviour. -/
theorem behaviour_of_ne_timeout (h : ClockMono c) {k : Nat} (hk : c k ≠ .timeout) :
    behaviour c = (c k).toBehaviour := by
  unfold behaviour
  split
  · next hex => rw [h.eq_of_ne_timeout (Classical.choose_spec hex) hk]
  · next hex => exact absurd ⟨k, hk⟩ hex

theorem behaviour_of_forall_timeout (hc : ∀ k, c k = .timeout) : behaviour c = .diverges := by
  unfold behaviour
  split
  · next hex => exact absurd (hc _) (Classical.choose_spec hex)
  · rfl

/-- A semantics diverges exactly when every clock times out. -/
theorem behaviour_eq_diverges_iff (h : ClockMono c) :
    behaviour c = .diverges ↔ ∀ k, c k = .timeout := by
  constructor
  · intro hb k
    refine Classical.byContradiction fun hk => ?_
    rw [behaviour_of_ne_timeout h hk, Result.toBehaviour_eq_diverges] at hb
    exact hk hb
  · exact behaviour_of_forall_timeout

/-- Every behaviour other than divergence is the behaviour of some clock. -/
theorem behaviour_eq_iff_of_ne_diverges (h : ClockMono c) {b : Behaviour α}
    (hb : b ≠ .diverges) : behaviour c = b ↔ ∃ k, (c k).toBehaviour = b := by
  constructor
  · intro hc
    by_cases hex : ∃ k, c k ≠ .timeout
    · obtain ⟨k, hk⟩ := hex
      exact ⟨k, by rw [← hc, behaviour_of_ne_timeout h hk]⟩
    · refine absurd ?_ hb
      rw [← hc]
      exact behaviour_of_forall_timeout fun k =>
        Classical.byContradiction fun hk => hex ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hne : c k ≠ .timeout := by
      intro ht
      rw [ht] at hk
      exact hb hk.symm
    rw [behaviour_of_ne_timeout h hne, hk]

theorem behaviour_eq_terminates_iff (h : ClockMono c) {value : α} :
    behaviour c = .terminates value ↔ ∃ k, c k = .ok value := by
  rw [behaviour_eq_iff_of_ne_diverges h (by simp)]
  refine exists_congr fun k => ?_
  cases c k <;> simp [Result.toBehaviour]

theorem behaviour_eq_resource_iff (h : ClockMono c) {failure : Resource} :
    behaviour c = .resource failure ↔ ∃ k, c k = .resource failure := by
  rw [behaviour_eq_iff_of_ne_diverges h (by simp)]
  refine exists_congr fun k => ?_
  cases c k <;> simp [Result.toBehaviour]

theorem behaviour_eq_trap_iff (h : ClockMono c) :
    behaviour c = .trap ↔ ∃ k, c k = .trap := by
  rw [behaviour_eq_iff_of_ne_diverges h (by simp)]
  refine exists_congr fun k => ?_
  cases c k <;> simp [Result.toBehaviour]

theorem behaviour_eq_stuck_iff (h : ClockMono c) :
    behaviour c = .stuck ↔ ∃ k, c k = .stuck := by
  rw [behaviour_eq_iff_of_ne_diverges h (by simp)]
  refine exists_congr fun k => ?_
  cases c k <;> simp [Result.toBehaviour]

/-- Behaviour depends only on the clocked outcomes. -/
theorem behaviour_congr {c' : Nat → Result α} (hc : ∀ k, c k = c' k) :
    behaviour c = behaviour c' := by
  have : c = c' := funext hc
  rw [this]

end behaviour

namespace Clocked

/-- The behaviour of a packaged clocked semantics. -/
noncomputable def behaviour {α : Type} (c : Clocked α) : Behaviour α := Sem.behaviour c.run

theorem behaviour_of_ne_timeout {α : Type} (c : Clocked α) {k : Nat}
    (hk : c.run k ≠ .timeout) : c.behaviour = (c.run k).toBehaviour :=
  Sem.behaviour_of_ne_timeout c.mono hk

end Clocked

/-! ## Explicit clock-bounded simulations (`SimClocked` and `SimClockedSafe`) -/

/-- A clocked semantics never gets stuck at any clock. -/
def NeverStuck {α : Type} (c : Nat → Result α) : Prop :=
  ∀ k, c k ≠ .stuck

/-- A clocked semantics never fails for a resource at any clock. -/
def NoResource {α : Type} (c : Nat → Result α) : Prop :=
  ∀ k fl, c k ≠ .resource fl

/-- Explicit clock-bounded simulation between `src` and `tgt` with value relation `R`,
explicit forward clock map `fFwd`, and explicit backward clock map `fBwd`:

- `fwd`: every terminating source run at clock `k` is matched by a terminating target run
  at the explicit clock `fFwd k` with an `R`-related value;
- `bwd`: every terminating target run at clock `k` comes from a terminating source run at
  the explicit clock `fBwd k` with an `R`-related value, or a stuck source at `fBwd k`;
- `bwdStuck`, `bwdTrap`, `fwdTrap`, `fwdRes`: preserve non-value outcomes so that
  `SimClocked` composes unconditionally (`SimClocked.comp`) and directly lifts to
  `Sem.Sim` and `Behaviour.Refines`. -/
structure SimClocked {α β : Type} (R : α → β → Prop) (fFwd fBwd : Nat → Nat)
    (src : Nat → Result α) (tgt : Nat → Result β) : Prop where
  /-- Forward clock bound: source termination at `k` gives target termination at `fFwd k`. -/
  fwd : ∀ k a, src k = .ok a → ∃ b, tgt (fFwd k) = .ok b ∧ R a b
  /-- Backward clock bound: target termination at `k` gives source termination or stuck at `fBwd k`. -/
  bwd : ∀ k b, tgt k = .ok b → (∃ a, src (fBwd k) = .ok a ∧ R a b) ∨ src (fBwd k) = .stuck
  /-- Backward stuck propagation: a stuck target at `k` comes only from a stuck source at `fBwd k`. -/
  bwdStuck : ∀ k, tgt k = .stuck → src (fBwd k) = .stuck
  /-- Backward trap propagation: a target trap at `k` comes from a source trap or stuck at `fBwd k`. -/
  bwdTrap : ∀ k, tgt k = .trap → src (fBwd k) = .trap ∨ src (fBwd k) = .stuck
  /-- Forward trap preservation: a source trap is matched by a target trap or resource failure. -/
  fwdTrap : ∀ k, src k = .trap → ∃ k', tgt k' = .trap ∨ ∃ fl, tgt k' = .resource fl
  /-- Forward resource propagation: a source resource failure is matched by a target resource failure. -/
  fwdRes : ∀ k fl, src k = .resource fl → ∃ k' fl', tgt k' = .resource fl'

/-- Safe (stuck-free) explicit clock-bounded simulation when the source satisfies `NeverStuck`. -/
structure SimClockedSafe {α β : Type} (R : α → β → Prop) (fFwd fBwd : Nat → Nat)
    (src : Nat → Result α) (tgt : Nat → Result β) : Prop where
  /-- Forward clock bound: source termination at `k` gives target termination at `fFwd k`. -/
  fwd : ∀ k a, src k = .ok a → ∃ b, tgt (fFwd k) = .ok b ∧ R a b
  /-- Safe backward clock bound (no `.stuck` disjunct): target termination at `k` gives
  source termination at `fBwd k`. -/
  bwd : ∀ k b, tgt k = .ok b → ∃ a, src (fBwd k) = .ok a ∧ R a b

namespace SimClocked

/-- Reflexive clock-bounded simulation for any reflexive value relation. -/
theorem refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (c : Nat → Result α) :
    SimClocked R _root_.id _root_.id c c where
  fwd _ a h := ⟨a, h, hR a⟩
  bwd _ a h := .inl ⟨a, h, hR a⟩
  bwdStuck _ h := h
  bwdTrap _ h := .inl h
  fwdTrap k h := ⟨k, .inl h⟩
  fwdRes k fl h := ⟨k, fl, h⟩

/-- Identity clock-bounded simulation with `Eq` and identity clock maps. -/
theorem id {α : Type} (c : Nat → Result α) : SimClocked Eq _root_.id _root_.id c c :=
  refl (fun _ => rfl) c

/-- Unconditional composition of explicit clock-bounded simulations:
forward clock maps compose in forward order (`fFwd₂ ∘ fFwd₁`), backward clock maps
compose in reverse order (`fBwd₁ ∘ fBwd₂`), and value relations compose relationally. -/
theorem comp {α β γ : Type} {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {fFwd₁ fBwd₁ fFwd₂ fBwd₂ : Nat → Nat}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β} {c₃ : Nat → Result γ}
    (h₁ : SimClocked R₁ fFwd₁ fBwd₁ c₁ c₂)
    (h₂ : SimClocked R₂ fFwd₂ fBwd₂ c₂ c₃) :
    SimClocked (fun a c => ∃ b, R₁ a b ∧ R₂ b c) (fFwd₂ ∘ fFwd₁) (fBwd₁ ∘ fBwd₂) c₁ c₃ where
  fwd k a ha := by
    obtain ⟨b, hb, hab⟩ := h₁.fwd k a ha
    obtain ⟨c, hc, hbc⟩ := h₂.fwd (fFwd₁ k) b hb
    exact ⟨c, hc, b, hab, hbc⟩
  bwd k c hc := by
    rcases h₂.bwd k c hc with ⟨b, hb, hbc⟩ | hst₂
    · rcases h₁.bwd (fBwd₂ k) b hb with ⟨a, ha, hab⟩ | hst₁
      · exact .inl ⟨a, ha, b, hab, hbc⟩
      · exact .inr hst₁
    · exact .inr (h₁.bwdStuck (fBwd₂ k) hst₂)
  bwdStuck k hst := h₁.bwdStuck (fBwd₂ k) (h₂.bwdStuck k hst)
  bwdTrap k htr := by
    rcases h₂.bwdTrap k htr with htr₂ | hst₂
    · exact h₁.bwdTrap (fBwd₂ k) htr₂
    · exact .inr (h₁.bwdStuck (fBwd₂ k) hst₂)
  fwdTrap k htr := by
    obtain ⟨k', h'⟩ := h₁.fwdTrap k htr
    rcases h' with htr₂ | ⟨fl, hres₂⟩
    · exact h₂.fwdTrap k' htr₂
    · obtain ⟨k'', fl', hres₃⟩ := h₂.fwdRes k' fl hres₂
      exact ⟨k'', .inr ⟨fl', hres₃⟩⟩
  fwdRes k fl hres := by
    obtain ⟨k', fl', hres₂⟩ := h₁.fwdRes k fl hres
    exact h₂.fwdRes k' fl' hres₂

/-- Weakening the forward clock bound under target clock monotonicity. -/
theorem mono_fwd {α β : Type} {R : α → β → Prop} {fFwd fFwd' fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hTgt : ClockMono tgt) (hle : ∀ k, fFwd k ≤ fFwd' k)
    (h : SimClocked R fFwd fBwd src tgt) :
    SimClocked R fFwd' fBwd src tgt where
  fwd k a ha := by
    obtain ⟨b, hb, hab⟩ := h.fwd k a ha
    exact ⟨b, hTgt.ok (hle k) hb, hab⟩
  bwd := h.bwd
  bwdStuck := h.bwdStuck
  bwdTrap := h.bwdTrap
  fwdTrap := h.fwdTrap
  fwdRes := h.fwdRes

/-- Weakening the backward clock bound under source clock monotonicity. -/
theorem mono_bwd {α β : Type} {R : α → β → Prop} {fFwd fBwd fBwd' : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hle : ∀ k, fBwd k ≤ fBwd' k)
    (h : SimClocked R fFwd fBwd src tgt) :
    SimClocked R fFwd fBwd' src tgt where
  fwd := h.fwd
  bwd k b hb := by
    rcases h.bwd k b hb with ⟨a, ha, hab⟩ | hst
    · exact .inl ⟨a, hSrc.ok (hle k) ha, hab⟩
    · exact .inr (by rw [hSrc (hle k) (by simp [hst]), hst])
  bwdStuck k hst := by
    have hs := h.bwdStuck k hst
    rw [hSrc (hle k) (by simp [hs]), hs]
  bwdTrap k htr := by
    rcases h.bwdTrap k htr with htr' | hst
    · exact .inl (by rw [hSrc (hle k) (by simp [htr']), htr'])
    · exact .inr (by rw [hSrc (hle k) (by simp [hst]), hst])
  fwdTrap := h.fwdTrap
  fwdRes := h.fwdRes

/-- Weakening the value relation. -/
theorem mono_rel {α β : Type} {R R' : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hR : ∀ a b, R a b → R' a b) (h : SimClocked R fFwd fBwd src tgt) :
    SimClocked R' fFwd fBwd src tgt where
  fwd k a ha := by
    obtain ⟨b, hb, hab⟩ := h.fwd k a ha
    exact ⟨b, hb, hR a b hab⟩
  bwd k b hb := by
    rcases h.bwd k b hb with ⟨a, ha, hab⟩ | hst
    · exact .inl ⟨a, ha, hR a b hab⟩
    · exact .inr hst
  bwdStuck := h.bwdStuck
  bwdTrap := h.bwdTrap
  fwdTrap := h.fwdTrap
  fwdRes := h.fwdRes

/-- Transporting `SimClocked` across pointwise-equal clocked semantics. -/
theorem congr {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src src' : Nat → Result α} {tgt tgt' : Nat → Result β}
    (h : SimClocked R fFwd fBwd src tgt)
    (hSrc : ∀ k, src' k = src k) (hTgt : ∀ k, tgt' k = tgt k) :
    SimClocked R fFwd fBwd src' tgt' where
  fwd k a ha := by
    rw [hSrc] at ha
    obtain ⟨b, hb, hab⟩ := h.fwd k a ha
    exact ⟨b, by rw [hTgt]; exact hb, hab⟩
  bwd k b hb := by
    rw [hTgt] at hb
    rcases h.bwd k b hb with ⟨a, ha, hab⟩ | hst
    · exact .inl ⟨a, by rw [hSrc]; exact ha, hab⟩
    · exact .inr (by rw [hSrc]; exact hst)
  bwdStuck k hst := by rw [hSrc]; exact h.bwdStuck k (by rw [← hTgt]; exact hst)
  bwdTrap k htr := by
    rw [hTgt] at htr
    rcases h.bwdTrap k htr with htr' | hst
    · exact .inl (by rw [hSrc]; exact htr')
    · exact .inr (by rw [hSrc]; exact hst)
  fwdTrap k htr := by
    rw [hSrc] at htr
    obtain ⟨k', h'⟩ := h.fwdTrap k htr
    exact ⟨k', by rw [hTgt]; exact h'⟩
  fwdRes k fl hres := by
    rw [hSrc] at hres
    obtain ⟨k', fl', h'⟩ := h.fwdRes k fl hres
    exact ⟨k', fl', by rw [hTgt]; exact h'⟩

/-- Eliminate the `.stuck` disjunct when the source satisfies `NeverStuck`. -/
theorem toSafe {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (h : SimClocked R fFwd fBwd src tgt) (hns : NeverStuck src) :
    SimClockedSafe R fFwd fBwd src tgt where
  fwd := h.fwd
  bwd k b hb := by
    rcases h.bwd k b hb with ⟨a, ha, hab⟩ | hst
    · exact ⟨a, ha, hab⟩
    · exact False.elim (hns (fBwd k) hst)

/-- Timeout preservation clause: a source timeout at `fBwd k` implies a target timeout
or resource failure at `k`. -/
theorem timeout_of_src_timeout {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (h : SimClocked R fFwd fBwd src tgt) {k : Nat} (ht : src (fBwd k) = .timeout) :
    tgt k = .timeout ∨ ∃ fl, tgt k = .resource fl := by
  cases htk : tgt k with
  | timeout => exact .inl rfl
  | resource fl => exact .inr ⟨fl, rfl⟩
  | ok b =>
    rcases h.bwd k b htk with ⟨_, ha, _⟩ | hst
    · rw [ht] at ha; cases ha
    · rw [ht] at hst; cases hst
  | trap =>
    rcases h.bwdTrap k htk with htr | hst
    · rw [ht] at htr; cases htr
    · rw [ht] at hst; cases hst
  | stuck =>
    have hst := h.bwdStuck k htk
    rw [ht] at hst; cases hst

/-- Behaviour-level forward termination from `SimClocked` under `ClockMono`. -/
theorem behaviour_fwd {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt) {a : α}
    (hb : behaviour src = .terminates a) :
    ∃ b, behaviour tgt = .terminates b ∧ R a b := by
  obtain ⟨k, hk⟩ := (behaviour_eq_terminates_iff hSrc).1 hb
  obtain ⟨b, htb, hab⟩ := h.fwd k a hk
  exact ⟨b, (behaviour_eq_terminates_iff hTgt).2 ⟨fFwd k, htb⟩, hab⟩

/-- Behaviour-level backward termination from `SimClocked` under `ClockMono`. -/
theorem behaviour_bwd {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt) {b : β}
    (hb : behaviour tgt = .terminates b) :
    (∃ a, behaviour src = .terminates a ∧ R a b) ∨ behaviour src = .stuck := by
  obtain ⟨k, hk⟩ := (behaviour_eq_terminates_iff hTgt).1 hb
  rcases h.bwd k b hk with ⟨a, ha, hab⟩ | hst
  · exact .inl ⟨a, (behaviour_eq_terminates_iff hSrc).2 ⟨fBwd k, ha⟩, hab⟩
  · exact .inr ((behaviour_eq_stuck_iff hSrc).2 ⟨fBwd k, hst⟩)

/-- Safe behaviour-level backward termination under `NeverStuck src`. -/
theorem behaviour_bwd_safe {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt) (hns : NeverStuck src) {b : β}
    (hb : behaviour tgt = .terminates b) :
    ∃ a, behaviour src = .terminates a ∧ R a b := by
  rcases h.behaviour_bwd hSrc hTgt hb with ⟨a, ha, hab⟩ | hst
  · exact ⟨a, ha, hab⟩
  · obtain ⟨k, hk⟩ := (behaviour_eq_stuck_iff hSrc).1 hst
    exact False.elim (hns k hk)

/-- Behaviour-level divergence preservation from `SimClocked` under `ClockMono`. -/
theorem behaviour_diverges {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt)
    (hb : behaviour src = .diverges) :
    behaviour tgt = .diverges ∨ ∃ fl, behaviour tgt = .resource fl := by
  have hdiv : ∀ k, src k = .timeout := (behaviour_eq_diverges_iff hSrc).1 hb
  by_cases hfail : ∃ k fl, tgt k = .resource fl
  · obtain ⟨k, fl, hk⟩ := hfail
    exact .inr ⟨fl, (behaviour_eq_resource_iff hTgt).2 ⟨k, hk⟩⟩
  · refine .inl ((behaviour_eq_diverges_iff hTgt).2 fun k => ?_)
    rcases h.timeout_of_src_timeout (hdiv (fBwd k)) with ht | ⟨fl, hres⟩
    · exact ht
    · exact False.elim (hfail ⟨k, fl, hres⟩)

/-- Behaviour-level trap preservation from `SimClocked` under `ClockMono`. -/
theorem behaviour_trap {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt)
    (hb : behaviour src = .trap) :
    behaviour tgt = .trap ∨ ∃ fl, behaviour tgt = .resource fl := by
  obtain ⟨k, hk⟩ := (behaviour_eq_trap_iff hSrc).1 hb
  obtain ⟨k', h'⟩ := h.fwdTrap k hk
  rcases h' with htr | ⟨fl, hres⟩
  · exact .inl ((behaviour_eq_trap_iff hTgt).2 ⟨k', htr⟩)
  · exact .inr ⟨fl, (behaviour_eq_resource_iff hTgt).2 ⟨k', hres⟩⟩

/-- Behaviour-level stuck propagation from `SimClocked` under `ClockMono`. -/
theorem behaviour_stuck {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt)
    (hb : behaviour tgt = .stuck) :
    behaviour src = .stuck := by
  obtain ⟨k, hk⟩ := (behaviour_eq_stuck_iff hTgt).1 hb
  exact (behaviour_eq_stuck_iff hSrc).2 ⟨fBwd k, h.bwdStuck k hk⟩

end SimClocked

namespace SimClockedSafe

/-- Reflexive safe clock-bounded simulation. -/
theorem refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (c : Nat → Result α) :
    SimClockedSafe R _root_.id _root_.id c c where
  fwd _ a h := ⟨a, h, hR a⟩
  bwd _ a h := ⟨a, h, hR a⟩

/-- Identity safe clock-bounded simulation. -/
theorem id {α : Type} (c : Nat → Result α) : SimClockedSafe Eq _root_.id _root_.id c c :=
  refl (fun _ => rfl) c

/-- Composition of safe clock-bounded simulations. -/
theorem comp {α β γ : Type} {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {fFwd₁ fBwd₁ fFwd₂ fBwd₂ : Nat → Nat}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β} {c₃ : Nat → Result γ}
    (h₁ : SimClockedSafe R₁ fFwd₁ fBwd₁ c₁ c₂)
    (h₂ : SimClockedSafe R₂ fFwd₂ fBwd₂ c₂ c₃) :
    SimClockedSafe (fun a c => ∃ b, R₁ a b ∧ R₂ b c) (fFwd₂ ∘ fFwd₁) (fBwd₁ ∘ fBwd₂) c₁ c₃ where
  fwd k a ha := by
    obtain ⟨b, hb, hab⟩ := h₁.fwd k a ha
    obtain ⟨c, hc, hbc⟩ := h₂.fwd (fFwd₁ k) b hb
    exact ⟨c, hc, b, hab, hbc⟩
  bwd k c hc := by
    obtain ⟨b, hb, hbc⟩ := h₂.bwd k c hc
    obtain ⟨a, ha, hab⟩ := h₁.bwd (fBwd₂ k) b hb
    exact ⟨a, ha, b, hab, hbc⟩

/-- Weakening the forward clock bound of a safe simulation. -/
theorem mono_fwd {α β : Type} {R : α → β → Prop} {fFwd fFwd' fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hTgt : ClockMono tgt) (hle : ∀ k, fFwd k ≤ fFwd' k)
    (h : SimClockedSafe R fFwd fBwd src tgt) :
    SimClockedSafe R fFwd' fBwd src tgt where
  fwd k a ha := by
    obtain ⟨b, hb, hab⟩ := h.fwd k a ha
    exact ⟨b, hTgt.ok (hle k) hb, hab⟩
  bwd := h.bwd

/-- Weakening the backward clock bound of a safe simulation. -/
theorem mono_bwd {α β : Type} {R : α → β → Prop} {fFwd fBwd fBwd' : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hle : ∀ k, fBwd k ≤ fBwd' k)
    (h : SimClockedSafe R fFwd fBwd src tgt) :
    SimClockedSafe R fFwd fBwd' src tgt where
  fwd := h.fwd
  bwd k b hb := by
    obtain ⟨a, ha, hab⟩ := h.bwd k b hb
    exact ⟨a, hSrc.ok (hle k) ha, hab⟩

/-- Weakening the value relation of a safe simulation. -/
theorem mono_rel {α β : Type} {R R' : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hR : ∀ a b, R a b → R' a b) (h : SimClockedSafe R fFwd fBwd src tgt) :
    SimClockedSafe R' fFwd fBwd src tgt where
  fwd k a ha := by
    obtain ⟨b, hb, hab⟩ := h.fwd k a ha
    exact ⟨b, hb, hR a b hab⟩
  bwd k b hb := by
    obtain ⟨a, ha, hab⟩ := h.bwd k b hb
    exact ⟨a, ha, hR a b hab⟩

/-- Transporting `SimClockedSafe` across pointwise-equal clocked semantics. -/
theorem congr {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src src' : Nat → Result α} {tgt tgt' : Nat → Result β}
    (h : SimClockedSafe R fFwd fBwd src tgt)
    (hSrc : ∀ k, src' k = src k) (hTgt : ∀ k, tgt' k = tgt k) :
    SimClockedSafe R fFwd fBwd src' tgt' where
  fwd k a ha := by
    rw [hSrc] at ha
    obtain ⟨b, hb, hab⟩ := h.fwd k a ha
    exact ⟨b, by rw [hTgt]; exact hb, hab⟩
  bwd k b hb := by
    rw [hTgt] at hb
    obtain ⟨a, ha, hab⟩ := h.bwd k b hb
    exact ⟨a, by rw [hSrc]; exact ha, hab⟩

/-- Behaviour-level forward termination from `SimClockedSafe`. -/
theorem behaviour_fwd {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClockedSafe R fFwd fBwd src tgt) {a : α}
    (hb : behaviour src = .terminates a) :
    ∃ b, behaviour tgt = .terminates b ∧ R a b := by
  obtain ⟨k, hk⟩ := (behaviour_eq_terminates_iff hSrc).1 hb
  obtain ⟨b, htb, hab⟩ := h.fwd k a hk
  exact ⟨b, (behaviour_eq_terminates_iff hTgt).2 ⟨fFwd k, htb⟩, hab⟩

/-- Behaviour-level backward termination from `SimClockedSafe`. -/
theorem behaviour_bwd {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClockedSafe R fFwd fBwd src tgt) {b : β}
    (hb : behaviour tgt = .terminates b) :
    ∃ a, behaviour src = .terminates a ∧ R a b := by
  obtain ⟨k, hk⟩ := (behaviour_eq_terminates_iff hTgt).1 hb
  obtain ⟨a, ha, hab⟩ := h.bwd k b hk
  exact ⟨a, (behaviour_eq_terminates_iff hSrc).2 ⟨fBwd k, ha⟩, hab⟩

end SimClockedSafe

end IxCC.Sem
