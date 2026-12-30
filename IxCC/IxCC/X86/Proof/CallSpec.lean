import IxCC.X86.Proof.Monotonicity
import IxCC.X86.Proof.X86WP

/-!
# Omnisemantics & Compositional Slicing (`IxCC.X86.Proof.CallSpec`)

Port of Kraken's `Kraken/OmniSemantics.lean` and `Kraken/X64/OmniSemantics.lean`
(MIT License, Copyright (c) 2026 AeneasVerif; see `IxCC/IxCC/X86/Proof/NOTICE`)
directly over `IxCC.X86` machine code (`IxMP.mixedStep`/`mixedRun`, `ByteEval.run`,
and `Spec.specRun`).

Provides:
- `Eventually`, `eventually_trans`, `eventually_weaken`, `LoopPost`, `tailrec_loop`.
- Machine-code-grounded `stepAt` (every step executes real `IxMP.mixedStep` on
  `Layout.encodeBytes p`, discharging `∃ fuel, mixedRun ... = .ok st'`).
- Layout-polymorphic `CallSpec` and `FragmentSpec` parameterized by `[WellFormedLayout p]`.
- Compositional offset-free combinators:
  * `Eventually.mono_of_slice`, `Eventually.append_left`, `Eventually.append_right`
  * `FragmentSpec.append`, `CallSpec.append`
  * `CallSpec.cons_label`, `CallSpec.with_entry`
  * **`CallSpec.of_slice`** (embed any verified function into a larger multi-kernel program
    with zero manual byte-offset arithmetic!)
  * `CallSpec.of_padded_bundle` (compose 16-byte-NOP-padded multi-symbol bundles matching
    `IxCC.X86.IxMP.Emit`)
  * `FragmentSpec.of_wpFlatS` & `FragmentSpec.of_wpS` (lift `X86WP` proofs straight into
    layout-polymorphic `FragmentSpec`!).
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.IxMP
open IxCC.X86.Proof.X86WP

/-! ## 1. Kraken Omnisemantics (`Eventually`, `LoopPost`, `tailrec_loop`) -/

abbrev Post (State : Type) := State → Prop

/-- Inductive total-correctness temporal operator (`Kraken/OmniSemantics.lean`). -/
inductive Eventually {State : Type} (trans : State → Post State → Prop) (post : Post State) :
    Post State where
  | done (initial : State) : post initial → Eventually trans post initial
  | step (initial : State) (mid_p : Post State) :
      trans initial mid_p →
      (∀ mid : State, mid_p mid → Eventually trans post mid) →
      Eventually trans post initial

theorem eventually_trans {State : Type} (trans : State → Post State → Prop)
    (p q : Post State) (initial : State)
    (e : Eventually trans p initial)
    (h : ∀ s, p s → Eventually trans q s) :
    Eventually trans q initial := by
  induction e with
  | done initial hp => exact h initial hp
  | step initial mid_p ht _ ih => exact .step initial mid_p ht ih

theorem eventually_weaken {State : Type} (trans : State → Post State → Prop)
    (p q : Post State) (initial : State)
    (h : ∀ s, p s → q s) :
    Eventually trans p initial → Eventually trans q initial :=
  fun hp => eventually_trans trans p q initial hp fun s hs => .done s (h s hs)

/-- Loop body postcondition for `tailrec_loop`: either `break` with exit postcondition or
`loop` with a strictly smaller ghost state and exit-postcondition update. -/
inductive LoopPost {State : Type} {Ghost : Sort _}
    (onLoop onExit : Ghost → Post State)
    (lt : Ghost → Ghost → Prop) (g : Ghost) (mid_s : State) : Prop where
  | break (exit : onExit g mid_s)
  | loop (g' : Ghost) (inv : onLoop g' mid_s)
      (dec : lt g' g) (upd : ∀ t_s, onExit g' t_s → onExit g t_s)

/-- Well-founded tail-recursive loop rule eliminating manual fuel threading. -/
theorem tailrec_loop {State : Type} {Ghost : Sort _}
    {trans : State → Post State → Prop} {post : Post State} {initial : State}
    (onLoop onExit : Ghost → Post State)
    (lt : Ghost → Ghost → Prop)
    (Hwf : WellFounded lt)
    (g0 : Ghost) :
    onLoop g0 initial →
    (∀ g state, onLoop g state → Eventually trans (LoopPost onLoop onExit lt g) state) →
    (∀ state, onExit g0 state → post state) →
    Eventually trans post initial := by
  intro hP hbody hpost
  induction g0 using Hwf.induction generalizing initial with
  | h g ih =>
      refine eventually_trans trans _ post initial (hbody g initial hP) ?_
      rintro mid_s (⟨hQ⟩ | ⟨g', hP', hlt, hQ'⟩)
      · exact .done mid_s (hpost mid_s hQ)
      · exact ih g' hlt hP' (fun t h => hpost t (hQ' t h))

/-! ## 2. Machine-Code-Grounded Step Relation (`stepAt`) & Fuel Extraction -/

/-- Valid instruction-boundary machine-code step of `p`: executes one instruction via the
real byte-level decoder `IxMP.mixedStep (Layout.encodeBytes p) l.start`. -/
def stepAt (p : AsmProgram) [l : Layout p] (st : Avx512State) (post : Post Avx512State) : Prop :=
  ∃ (k : Nat) (d : AsmDirective) (st' : Avx512State),
    p[k]? = some d ∧
    d.isExecutable = true ∧
    d.valid = true ∧
    st.rip = Layout.addrOf p k ∧
    mixedStep (Layout.encodeBytes p) l.start st = .ok st' ∧
    post st'

/-- **Exact machine-code soundness:** any `Eventually (stepAt p) post st` proof yields a concrete
fuel witness under `IxMP.mixedRun` on the real encoded bytes `Layout.encodeBytes p`! -/
theorem eventually_stepAt_to_mixedRun {p : AsmProgram} [l : Layout p]
    {post : Post Avx512State} {st : Avx512State}
    (h : Eventually (stepAt p) post st) :
    ∃ (fuel : Nat) (st' : Avx512State),
      mixedRun (Layout.encodeBytes p) l.start fuel st = .ok st' ∧ post st' := by
  induction h with
  | done s hp => exact ⟨0, s, rfl, hp⟩
  | step s mid_p hstep _ ih =>
      obtain ⟨_, _, s₁, _, _, _, _, hmstep, hmid⟩ := hstep
      obtain ⟨fuel, st', hrun, hpost⟩ := ih s₁ hmid
      refine ⟨fuel + 1, st', ?_, hpost⟩
      simp only [mixedRun, hmstep, bind, Except.bind, hrun]

/-- Step one executable directive `p[k]? = some d` into `Eventually (stepAt p)`. -/
theorem stepAt_directive {p : AsmProgram} [l : WellFormedLayout p]
    {k : Nat} {d : AsmDirective} (hd : p[k]? = some d)
    (hexec : d.isExecutable = true) (hvalid : d.valid = true)
    {st st' : Avx512State} {post : Post Avx512State}
    (hrip : st.rip = Layout.addrOf p k)
    (hstep : mixedStep (Layout.encodeBytes p) l.start st = .ok st')
    (hnext : Eventually (stepAt p) post st') :
    Eventually (stepAt p) post st :=
  .step st (fun s => s = st') ⟨k, d, st', hd, hexec, hvalid, hrip, hstep, rfl⟩
    (fun _ hs => hs ▸ hnext)

/-! ## 3. Layout-Polymorphic `CallSpec` & `FragmentSpec` -/

namespace CallSpec

scoped macro "solve_side" : tactic =>
  `(tactic| first | with_reducible assumption | exact AsmProgram.labelClosed_of_bool (by decide +kernel) | decide +kernel | exact of_decide_eq_true rfl)

scoped macro "solve_entry" : tactic =>
  `(tactic| first | exact True.intro | solve_side | simp [AsmProgram.labels])

end CallSpec

open scoped CallSpec

/-- Layout-polymorphic procedure contract (`Kraken.CallSpec`):
starting at `entry` (`none` = start of `p`, `some e` = address of label `e`) under ANY
`[WellFormedLayout p]`, execution reaches `ra` satisfying `Post s st`. -/
def CallSpec (p : AsmProgram) [l : WellFormedLayout p]
    (entry : Option Label) (ra : Word)
    (Pre : Avx512State → Prop) (Post : Avx512State → Avx512State → Prop)
    (h : match entry with | none => True | some e => e ∈ p.labels := by solve_entry) : Prop :=
  ∀ s : Avx512State,
    s.rip = (match entry, h with
      | none, _ => l.start
      | some e, he => ((Layout.toLabels p).label? e).get (Layout.label?_isSome_of_mem he)) →
    Pre s →
    Eventually (stepAt p) (fun st => st.rip = ra ∧ Post s st) s

/-- Layout-polymorphic straight-line / fallthrough fragment contract (`Kraken.FragmentSpec`):
starts at `l.start` and exits cleanly at `Layout.addrOf p p.length`. -/
abbrev FragmentSpec (p : AsmProgram) [l : WellFormedLayout p]
    (Pre : Avx512State → Prop) (Post : Avx512State → Avx512State → Prop) : Prop :=
  CallSpec p none (Layout.addrOf p p.length) Pre Post

theorem CallSpec.eq_of_findIdx? {p : AsmProgram} [l : WellFormedLayout p]
    {entry : Label} {k : Nat} (hk : p.findIdx? (AsmDirective.isLabel entry) = some k)
    {ra : Word} {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop}
    {h : entry ∈ p.labels} :
    CallSpec p (some entry) ra Pre Post h =
      ∀ s : Avx512State, s.rip = Layout.addrOf p k → Pre s →
        Eventually (stepAt p) (fun st => st.rip = ra ∧ Post s st) s := by
  simp [CallSpec, Layout.label?_eq_some_addrOf hk]

theorem CallSpec.with_entry {p : AsmProgram} [l : WellFormedLayout p]
    {entry : Label} {ra : Word}
    {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop}
    (hs : CallSpec p none ra Pre Post)
    {h : entry ∈ p.labels}
    (hoff : p.offsetOf (p.findIdx (AsmDirective.isLabel entry)) = 0 := by
      first | rfl | decide | simp [AsmProgram.offsetOf, AsmDirective.isLabel, AsmDirective.byteLen]) :
    CallSpec p (some entry) ra Pre Post h := by
  have hmem := AsmProgram.mem_labels_iff.mp h
  have hex : ∃ d ∈ p, AsmDirective.isLabel entry d = true :=
    ⟨.label entry, hmem, by simp [AsmDirective.isLabel]⟩
  have hlt : p.findIdx (AsmDirective.isLabel entry) < p.length := List.findIdx_lt_length.mpr hex
  have hfind : p.findIdx? (AsmDirective.isLabel entry) = some (p.findIdx (AsmDirective.isLabel entry)) := by
    rw [List.findIdx?_eq_guard_findIdx_lt]
    simp [Option.guard, hlt]
  rw [CallSpec.eq_of_findIdx? hfind, Layout.addrOf, hoff, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  exact hs

/-! ## 4. Monotonicity & Compositional Slicing (`Eventually.mono_of_slice`, `CallSpec.of_slice`) -/

private theorem wellFormedLayout_eq {p : AsmProgram} :
    ∀ (l₁ l₂ : WellFormedLayout p), l₁.start = l₂.start → l₁ = l₂
  | @WellFormedLayout.mk _ (Layout.mk _) _ _ _, @WellFormedLayout.mk _ (Layout.mk _) _ _ _, h => by
      dsimp only [Layout.start] at h
      cases h
      rfl

private theorem eventually_cast {p₁ p₂ : AsmProgram} (heq : p₁ = p₂)
    (l₁ : WellFormedLayout p₁) (l₂ : WellFormedLayout p₂) (hstart : l₁.start = l₂.start)
    {Q : Post Avx512State} {init : Avx512State}
    (h : @Eventually _ (@stepAt p₁ l₁.toLayout) Q init) :
    @Eventually _ (@stepAt p₂ l₂.toLayout) Q init := by
  subst heq
  cases wellFormedLayout_eq l₁ l₂ hstart
  exact h

/-- **Slice Monotonicity for `Eventually`:** any execution proof for a `LabelClosed` subprogram `sub`
lifts untouched into `p = (pre ++ sub) ++ post`! -/
theorem Eventually.mono_of_slice (pre sub post : AsmProgram)
    [l : WellFormedLayout ((pre ++ sub) ++ post)] (hclosed : sub.LabelClosed)
    {Q : Post Avx512State} {init : Avx512State}
    (h : letI := (l.take (pre ++ sub)).drop pre
         Eventually (stepAt sub) Q init) :
    Eventually (stepAt ((pre ++ sub) ++ post)) Q init := by
  letI l_ps : WellFormedLayout (pre ++ sub) := l.take (pre ++ sub)
  letI l_sub : WellFormedLayout sub := l_ps.drop pre
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
      obtain ⟨k, d, st', hd, hexec, hvalid, hrip, hmstep, hmid⟩ := hstep
      have hlt : k < sub.length := (List.getElem?_eq_some_iff.mp hd).1
      have hd_p : ((pre ++ sub) ++ post)[pre.length + k]? = some d := by
        rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hd
      have hrip_p : s.rip = Layout.addrOf ((pre ++ sub) ++ post) (pre.length + k) := by
        have h1 := Layout.addrOf_drop pre sub (l := l_ps.toLayout) k
        have h2 := Layout.addrOf_take (pre ++ sub) post (l := l.toLayout) (k := pre.length + k) (by simp; omega)
        exact hrip.trans (h1.trans h2)
      have hmstep_p : mixedStep (Layout.encodeBytes ((pre ++ sub) ++ post)) l.start s = .ok st' := by
        rw [mixedStep_of_slice pre sub post hclosed hd hexec hvalid s hrip]
        exact hmstep
      exact .step s mid_p ⟨pre.length + k, d, st', hd_p, hexec, hvalid, hrip_p, hmstep_p, hmid⟩ ih

theorem Eventually.append_left (p₁ p₂ : AsmProgram) [l : WellFormedLayout (p₁ ++ p₂)]
    (hclosed : p₁.LabelClosed) (Q : Post Avx512State) (init : Avx512State)
    (h : letI := l.take p₁; Eventually (stepAt p₁) Q init) :
    Eventually (stepAt (p₁ ++ p₂)) Q init := by
  letI l_eq : WellFormedLayout (([] ++ p₁) ++ p₂) := l
  have h1 : @Eventually _ (@stepAt p₁ ((l_eq.take ([] ++ p₁)).drop []).toLayout) Q init :=
    eventually_cast rfl (l.take p₁) ((l_eq.take ([] ++ p₁)).drop [])
      (by change l.start = l.start + UInt64.ofNat 0; exact (UInt64.add_zero _).symm) h
  exact Eventually.mono_of_slice [] p₁ p₂ (l := l_eq) hclosed h1

theorem Eventually.append_right (p₁ p₂ : AsmProgram) [l : WellFormedLayout (p₁ ++ p₂)]
    (hclosed : p₂.LabelClosed) (Q : Post Avx512State) (init : Avx512State)
    (h : letI := l.drop p₁; Eventually (stepAt p₂) Q init) :
    Eventually (stepAt (p₁ ++ p₂)) Q init := by
  have hnil : (p₁ ++ p₂) ++ [] = p₁ ++ p₂ := List.append_nil _
  letI l_eq : WellFormedLayout ((p₁ ++ p₂) ++ []) :=
    { start := l.start
      size_lt := by simpa [hnil] using l.size_lt
      no_wrap := by simpa [hnil] using l.no_wrap
      unique_labels := by simpa [hnil] using l.unique_labels }
  have h1 : @Eventually _ (@stepAt p₂ ((l_eq.take (p₁ ++ p₂)).drop p₁).toLayout) Q init :=
    eventually_cast rfl (l.drop p₁) ((l_eq.take (p₁ ++ p₂)).drop p₁) rfl h
  exact eventually_cast hnil l_eq l rfl (Eventually.mono_of_slice p₁ p₂ [] (l := l_eq) hclosed h1)

private theorem append_core {p₁ p₂ : AsmProgram} [l : WellFormedLayout (p₁ ++ p₂)]
    {ra : Word} {Pre Pre₁ Pre₂ : Avx512State → Prop}
    {Post₁ Post₂ Post : Avx512State → Avx512State → Prop}
    (hs₁ : letI := l.take p₁; FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : letI := l.drop p₁; CallSpec p₂ none ra Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂)
    (h₁ : p₁.LabelClosed) (h₂ : p₂.LabelClosed) :
    CallSpec (p₁ ++ p₂) none ra Pre Post := by
  intro s₀ hrip₀ hp₀
  refine eventually_trans _ _ _ _
    (Eventually.append_left p₁ p₂ h₁ _ _ (hs₁ s₀ hrip₀ (hpre s₀ hp₀))) ?_
  rintro s₁ ⟨hrip₁, hp₁⟩
  have hrip₁' : s₁.rip = (l.drop p₁).start := by
    rw [hrip₁, Layout.addrOf_take_length p₁ p₂ (l := l.toLayout)]
  exact eventually_weaken _ _ _ _
    (fun s₂ ⟨hrip₂, hp₂⟩ => ⟨hrip₂, hpost s₀ s₁ s₂ hp₀ hp₁ hp₂⟩)
    (Eventually.append_right p₁ p₂ h₂ _ _ (hs₂ s₁ hrip₁' (hmid s₀ s₁ hp₀ hp₁)))

/-- Compose a `FragmentSpec p₁` followed by a `CallSpec p₂`. -/
theorem CallSpec.append {p₁ p₂ : AsmProgram} [l : WellFormedLayout (p₁ ++ p₂)]
    {ra : Word} {Pre Pre₁ Pre₂ : Avx512State → Prop}
    {Post₁ Post₂ Post : Avx512State → Avx512State → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : ∀ [WellFormedLayout p₂], CallSpec p₂ none ra Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀ := by first | exact fun _ h => h | grind)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by
      first | exact fun _ s₁ _ _ h₁ h₂ => Exists.intro s₁ (And.intro h₁ h₂) | grind)
    (h₁ : p₁.LabelClosed := by solve_side) (h₂ : p₂.LabelClosed := by solve_side) :
    CallSpec (p₁ ++ p₂) none ra Pre Post :=
  append_core (@hs₁ (l.take p₁)) (@hs₂ (l.drop p₁)) hpre hmid hpost h₁ h₂

/-- Compose two `FragmentSpec`s sequentially with zero byte-offset arithmetic! -/
theorem FragmentSpec.append {p₁ p₂ : AsmProgram} [l : WellFormedLayout (p₁ ++ p₂)]
    {Pre Pre₁ Pre₂ : Avx512State → Prop}
    {Post₁ Post₂ Post : Avx512State → Avx512State → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : ∀ [WellFormedLayout p₂], FragmentSpec p₂ Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀ := by first | exact fun _ h => h | grind)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by
      first | exact fun _ s₁ _ _ h₁ h₂ => Exists.intro s₁ (And.intro h₁ h₂) | grind)
    (h₁ : p₁.LabelClosed := by solve_side) (h₂ : p₂.LabelClosed := by solve_side) :
    FragmentSpec (p₁ ++ p₂) Pre Post := by
  have hend : Layout.addrOf (p₁ ++ p₂) (p₁ ++ p₂).length =
      @Layout.addrOf p₂ (l.toLayout.drop p₁) p₂.length := by
    rw [List.length_append, Layout.addrOf_drop p₁ p₂ p₂.length (l := l.toLayout)]
  rw [FragmentSpec, hend]
  exact append_core (@hs₁ (l.take p₁)) (@hs₂ (l.drop p₁)) hpre hmid hpost h₁ h₂

/-- Prepend a zero-size `.label lbl` onto a `CallSpec`. -/
theorem CallSpec.cons_label {lbl : Label} {body : AsmProgram}
    [l : WellFormedLayout (.label lbl :: body)] {ra : Word}
    {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop}
    (h : ∀ [WellFormedLayout body], CallSpec body none ra Pre Post)
    (hclosed : body.LabelClosed := by solve_side) :
    CallSpec (.label lbl :: body) none ra Pre Post := by
  intro s₀ hrip₀ hp₀
  letI l' : WellFormedLayout ([.label lbl] ++ body) := l
  have hstart : (l'.drop [.label lbl]).start = l.start := by
    change l.start + UInt64.ofNat 0 = l.start
    exact UInt64.add_zero _
  exact Eventually.append_right [.label lbl] body (l := l') hclosed _ _
    (@h (l'.drop [.label lbl]) s₀ (by rw [hrip₀, hstart]) hp₀)

/-- **Kraken `CallSpec.of_slice` for `IxCC.X86`:**
Embed ANY verified `LabelClosed` sub-program `sub` (at slice index `k` inside a larger
linked program `p`, e.g. a multi-kernel ELF bundle) with **ZERO manual byte-offset threading**! -/
theorem CallSpec.of_slice {p sub : AsmProgram} [l : WellFormedLayout p]
    {entry : Option Label} {ra : Word}
    {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop}
    {hsub : match (generalizing := false) entry with
      | none => True | some e => e ∈ sub.labels}
    (hs : ∀ [WellFormedLayout sub], CallSpec sub entry ra Pre Post hsub)
    (k : Nat := entry.elim 0 fun e => p.findIdx (AsmDirective.isLabel e) - sub.findIdx (AsmDirective.isLabel e))
    (hdrop : (p.drop k).take sub.length = sub := by first | decide +kernel | rfl)
    (hk : entry = none → k = 0 := by
      intro h; first | exact (Option.some_ne_none _ h).elim | rfl | (rw [h]; rfl))
    (hclosed : sub.LabelClosed := by solve_side) :
    CallSpec p entry ra Pre Post (by
      cases entry with
      | none => trivial
      | some e =>
          have hmem : AsmDirective.label e ∈ sub := AsmProgram.mem_labels_iff.mp hsub
          rw [← hdrop] at hmem
          exact AsmProgram.mem_labels_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hmem))) := by
  cases entry with
  | none =>
      have hk0 : k = 0 := hk rfl
      subst hk0
      simp only [List.drop_zero] at hdrop
      have hsplit : p = sub ++ p.drop sub.length := by
        have ht := (List.take_append_drop sub.length p).symm
        rw [hdrop] at ht
        exact ht
      generalize p.drop sub.length = post at hsplit
      subst hsplit
      intro s₀ hrip₀ hp₀
      exact Eventually.append_left sub post hclosed _ _ (@hs (l.take sub) s₀ hrip₀ hp₀)
  | some e =>
      have hsplit : p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
        have h1 : p.drop k = sub ++ p.drop (k + sub.length) := by
          have ht := (List.take_append_drop sub.length (p.drop k)).symm
          rw [hdrop, List.drop_drop] at ht
          exact ht
        have ht := (List.take_append_drop k p).symm
        rw [h1, ← List.append_assoc] at ht
        exact ht
      generalize p.take k = pre at hsplit
      generalize p.drop (k + sub.length) = post at hsplit
      subst hsplit
      letI l_ps : WellFormedLayout (pre ++ sub) := l.take (pre ++ sub)
      letI l_sub : WellFormedLayout sub := l_ps.drop pre
      have hsubL : @Layout.toLabels sub l_sub.toLayout ⊆ Layout.toLabels ((pre ++ sub) ++ post) :=
        labels_slice_subset pre sub post
      intro s₀ hrip₀ hp₀
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Layout.label?_isSome_of_mem (l := l_sub.toLayout) hsub)
      have ha_p : (Layout.toLabels ((pre ++ sub) ++ post)).label? e = some a := hsubL e a ha
      have hrip_sub : s₀.rip = ((@Layout.toLabels sub l_sub.toLayout).label? e).get
          (Layout.label?_isSome_of_mem (l := l_sub.toLayout) hsub) := by
        simpa [ha, ha_p] using hrip₀
      exact Eventually.mono_of_slice pre sub post hclosed (@hs l_sub s₀ hrip_sub hp₀)

/-! ## 5. Direct Bridge From `X86WP` (`wpFlatS` / `wpS`) to `FragmentSpec` -/

/-- Lift any `wpFlatS` proof for a linear `List FlatInstr` directly into a layout-polymorphic
`FragmentSpec (AsmProgram.ofFlatInstrs prog)`! -/
theorem FragmentSpec.of_wpFlatS {prog : List FlatInstr} [l : WellFormedLayout (AsmProgram.ofFlatInstrs prog)]
    {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop} {M : Avx512State → SepPred}
    (hvalid : ∀ ins ∈ prog, ins.valid = true)
    (hlinear : ∀ ins ∈ prog, ∀ s s', execFlat ins ins.encode.length s = .ok s' →
      s'.rip = s.rip + UInt64.ofNat ins.encode.length)
    (hmem : ∀ s, Pre s → s.core.memory ⊨ M s)
    (hwp : ∀ s, Pre s → wpFlatS prog (fun s' => Post s s') s (M s)) :
    FragmentSpec (AsmProgram.ofFlatInstrs prog) Pre Post := by
  intro s₀ hrip₀ hpre₀
  obtain ⟨stFinal, hseq, hpost⟩ := hwp s₀ hpre₀ s₀.core.memory (hmem s₀ hpre₀)
  have hgo : ∀ (k : Nat) (s : Avx512State),
      k ≤ prog.length →
      s.rip = Layout.addrOf (AsmProgram.ofFlatInstrs prog) k →
      execFlatSeq (prog.drop k) s = .ok stFinal →
      Eventually (stepAt (AsmProgram.ofFlatInstrs prog))
        (fun st => st.rip = Layout.addrOf (AsmProgram.ofFlatInstrs prog) (AsmProgram.ofFlatInstrs prog).length ∧
          Post s₀ st) s := by
    intro k
    induction hrem : prog.length - k generalizing k with
    | zero =>
        intro s hle hrip hdrop
        have hk : k = prog.length := by omega
        subst hk
        rw [List.drop_length] at hdrop
        cases hdrop
        refine .done _ ⟨?_, hpost⟩
        simpa [AsmProgram.ofFlatInstrs] using hrip
    | succ m ih =>
        intro s hle hrip hdrop
        have hlt : k < prog.length := by omega
        let ins := prog[k]'hlt
        have hdk : prog.drop k = ins :: prog.drop (k + 1) := List.drop_eq_getElem_cons hlt
        rw [hdk] at hdrop
        simp only [execFlatSeq, bind, Except.bind] at hdrop
        cases hx : execFlat ins ins.encode.length s with
        | error e => rw [hx] at hdrop; cases hdrop
        | ok mid =>
            rw [hx] at hdrop
            have hd_mem : (AsmProgram.ofFlatInstrs prog)[k]? = some (.flat ins) := by
              simp [AsmProgram.ofFlatInstrs, List.getElem?_eq_getElem hlt, ins]
            have hinsV : ins.valid = true := hvalid ins (List.getElem_mem hlt)
            obtain ⟨ins', hhead, hmstep⟩ := mixedStep_at_directive (AsmProgram.ofFlatInstrs prog)
              hd_mem rfl hinsV s hrip
            simp only [AsmDirective.headFlatInstr, Option.some.injEq] at hhead
            subst hhead
            have hmok : mixedStep (Layout.encodeBytes (AsmProgram.ofFlatInstrs prog)) l.start s = .ok mid := by
              rw [hmstep, hx]
            have hmidRip : mid.rip = Layout.addrOf (AsmProgram.ofFlatInstrs prog) (k + 1) := by
              rw [hlinear ins (List.getElem_mem hlt) s mid hx, hrip,
                  Layout.addrOf_succ (AsmProgram.ofFlatInstrs prog) hd_mem]
              rfl
            exact stepAt_directive hd_mem rfl hinsV hrip hmok
              (ih (k + 1) (by omega) mid (by omega) hmidRip hdrop)
  exact hgo 0 s₀ (Nat.zero_le _) (by simpa using hrip₀) (by simpa using hseq)

/-- Helper to pad an `AsmProgram` to a 16-byte boundary using `AsmDirective.nopPad` (matching
`IxCC.X86.IxMP.Emit.padList16`). -/
def padProgram16 (p : AsmProgram) : AsmProgram :=
  if p.byteSize % 16 == 0 then p else p ++ [.nopPad (16 - p.byteSize % 16)]

/-- **Offset-Free Multi-Kernel Bundle Theorem (`CallSpec.of_padded_bundle`):**
Any kernel verified once under `[WellFormedLayout sub]` lifts automatically into a 16-byte-padded
multi-symbol bundle without changing a single line of its proof! -/
theorem CallSpec.of_padded_bundle {pre sub post : AsmProgram}
    [l : WellFormedLayout ((pre ++ padProgram16 sub) ++ post)]
    {entry : Label} {ra : Word}
    {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop}
    (hsub : entry ∈ sub.labels)
    (hs : ∀ [WellFormedLayout sub], CallSpec sub (some entry) ra Pre Post hsub)
    (hclosed : sub.LabelClosed := by solve_side) :
    CallSpec ((pre ++ padProgram16 sub) ++ post) (some entry) ra Pre Post (by
      have hpad : entry ∈ (padProgram16 sub).labels := by
        unfold padProgram16
        by_cases hrem : (sub.byteSize % 16 == 0) = true
        · rw [ite_eq_left hrem]; exact hsub
        · rw [ite_eq_right hrem, AsmProgram.labels_append]; exact List.mem_append_left _ hsub
      rw [AsmProgram.labels_append, AsmProgram.labels_append]
      exact List.mem_append_left _ (List.mem_append_right _ hpad)) := by
  have hdrop : (((pre ++ padProgram16 sub) ++ post).drop pre.length).take sub.length = sub := by
    unfold padProgram16
    by_cases hrem : (sub.byteSize % 16 == 0) = true
    · rw [ite_eq_left hrem, List.append_assoc, List.drop_left, List.take_left]
    · rw [ite_eq_right hrem, List.append_assoc, List.append_assoc, List.drop_left, List.take_left]
  exact CallSpec.of_slice hs pre.length hdrop (by intro h; cases h) hclosed

/-- Transport a `CallSpec` across a propositional program equality `p₁ = p₂` (e.g., list
associativity regrouping) without dependent-type casts! -/
theorem CallSpec.cast_prog {p₁ p₂ : AsmProgram} (heq : p₁ = p₂)
    [l₁ : WellFormedLayout p₁] [l₂ : WellFormedLayout p₂] (hstart : l₁.start = l₂.start)
    {entry : Option Label} {ra : Word}
    {Pre : Avx512State → Prop} {Post : Avx512State → Avx512State → Prop}
    {h₁ : match (generalizing := false) entry with | none => True | some e => e ∈ p₁.labels}
    {h₂ : match (generalizing := false) entry with | none => True | some e => e ∈ p₂.labels}
    (hs : CallSpec p₁ entry ra Pre Post h₁) :
    CallSpec p₂ entry ra Pre Post h₂ := by
  subst heq
  cases wellFormedLayout_eq l₁ l₂ hstart
  exact hs

end IxCC.X86.Proof
