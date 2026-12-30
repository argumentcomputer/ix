import IxCC.Sem.Clocked
import IxCC.Sem.Simulation
import IxCC.Recheck.Proof.StructuredFront

/-! # Explicit Clocked Front-Half Simulation & Internal-Function Provenance (`S2-3`)

Strengthens `IxCC.Recheck.Proof.StructuredFront` along two axes needed by downstream
certified backend bridges (Square 3 / `CertifiedBindings23`):

1. **Explicit clock-bounded simulations (`SimClocked` across `Src → Lam → Anf → Fir`):**
   - Bridges `Sem.SimClocked` to `Sem.Sim` (`SimClocked.toSim`, `SimClocked.ofSim`,
     `SimClocked.ofSim_clock`, `SimClocked.exists_of_sim`) and `Sem.Behaviour.Refines`
     (`SimClocked.toRefines`).
   - Extracts explicit `SimClocked` witnesses for each front-half stage:
     - `lamErase_simClocked_of_bound` / `lamErase_simClocked_fwd` (`Src → Lam`, exact
       backward clock `id`),
     - `anf_to_fir_simClocked` / `front_fir_anf_to_fir_clocked_sim` (`Anf → Fir`, exact
       forward clock `id` and explicit backward clock `k ↦ Fir.tickBound A * (k + 1)`),
     - `front_fir_simClocked_of_anf_bound` / `front_fir_simClocked` (3-stage composition
       via `SimClocked.comp` retaining `StructuredOutRel` / `Fir.Proof.VR`),
     - `front_fir_structured_forward_clocked_explicit` (explicit end-to-end forward clock
       `fAnf (fLam kSrc)` into `Fir.run ... = .ok w ∧ Fir.Proof.VR f.anf vAnf w`),
     - `front_fir_structured_backward_clocked_explicit` / `_safe` (explicit backward clock
       `Fir.tickBound f.anf * (kFir + 1) (+ 1)` back to `Src.run`, with zero clock hypotheses).

2. **Internal-function provenance & forward/backward simulation (`Src.CId → Lam → Anf → Fir`):**
   - Proves that every global `gLam` emitted by `Lam.erase` maps back to its key in the
     erasure key table (`erase_spec_internal`), lifting `Lam.Erase.Proof.Setting.run_correct`
     to arbitrary non-root internal helpers.
   - Provides per-global `Sem.Sim` theorems across `Anf.convert`, `Shrink`, `Inline`,
     `Specialize`, `Prune`, `Entry`, `Defun`, `Defun.Narrow`, and `DeadParam` without
     requiring `g ∈ roots`.
   - Defines `InternalProvenance f c gLam gAnf fid` and a decidable, kernel-evaluable
     checker `checkInternalProvenance cfg cert f c gLam gAnf fid : Bool` with soundness
     theorem `internalProvenance_of_check`.
   - Proves `fir_internal_forward_clocked` (exact clock `kAnf` into `Fir.evalCall`),
     `front_fir_internal_forward`, `front_fir_internal_forward_vr`,
     `front_fir_internal_forward_vr_clocked`, `front_fir_internal_forward_clocked_explicit`,
     and `front_fir_internal_backward_clocked` / `_safe` WITHOUT requiring `c ∈ f.src.roots`
     or `fid ∈ f.fir.exports`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

/-! ## Section 1: `Sem.SimClocked` Bridges to `Sem.Sim` and `Sem.Behaviour.Refines` -/

namespace IxCC.Sem

/-- A simulation propagates `NoResource` backward from target to source. -/
theorem NoResource.of_sim {α β : Type} {R : α → β → Prop} {f : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hs : Sim R f src tgt) (ht : NoResource tgt) : NoResource src := by
  intro k fl hres
  obtain ⟨k', h'⟩ := hs.forward k (by simp [hres])
  rw [hres] at h'
  obtain ⟨fl', hfl'⟩ := h'.of_resource
  exact ht k' fl' hfl'

namespace SimClocked

/-- Every `SimClocked` directly induces a `Sem.Sim` with clock map `fBwd`. -/
theorem toSim {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (h : SimClocked R fFwd fBwd src tgt) : Sim R fBwd src tgt where
  forward k hk := by
    cases hsk : src k with
    | ok a =>
      obtain ⟨b, hb, hab⟩ := h.fwd k a hsk
      exact ⟨fFwd k, by rw [hb]; exact .ok hab⟩
    | timeout => exact absurd hsk hk
    | resource fl =>
      obtain ⟨k', fl', hres⟩ := h.fwdRes k fl hsk
      exact ⟨k', by rw [hres]; exact .resource fl'⟩
    | trap =>
      obtain ⟨k', htr⟩ := h.fwdTrap k hsk
      rcases htr with htr | ⟨fl, hres⟩
      · exact ⟨k', by rw [htr]; exact .trap⟩
      · exact ⟨k', by rw [hres]; exact .resource fl⟩
    | stuck => exact ⟨0, .stuck⟩
  timeout k ht := h.timeout_of_src_timeout ht

/-- Bridge from `SimClocked` to `Behaviour.Refines` under clock monotonicity. -/
theorem toRefines {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hSrc : ClockMono src) (hTgt : ClockMono tgt)
    (h : SimClocked R fFwd fBwd src tgt) :
    Behaviour.Refines R (behaviour src) (behaviour tgt) :=
  h.toSim.refines hSrc hTgt

/-- Construct `SimClocked` from `Sem.Sim` and an explicit forward simulation witness. -/
theorem ofSim {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hTgt : ClockMono tgt) (hs : Sim R fBwd src tgt)
    (hfwd : ∀ k a, src k = .ok a → ∃ b, tgt (fFwd k) = .ok b ∧ R a b) :
    SimClocked R fFwd fBwd src tgt where
  fwd := hfwd
  bwd k b hb := by
    have h := hs.backward hTgt (k := k) (by simp [hb])
    rw [hb] at h
    exact h.of_ok
  bwdStuck k hst := by
    have h := hs.backward hTgt (k := k) (by simp [hst])
    rw [hst] at h
    exact h.of_stuck
  bwdTrap k htr := by
    have h := hs.backward hTgt (k := k) (by simp [htr])
    rw [htr] at h
    exact h.of_trap
  fwdTrap k htr := by
    obtain ⟨k', h'⟩ := hs.forward k (by simp [htr])
    rw [htr] at h'
    generalize htk' : tgt k' = r at h'
    cases h' with
    | trap => exact ⟨k', .inl htk'⟩
    | resource fl => exact ⟨k', .inr ⟨fl, htk'⟩⟩
  fwdRes k fl hres := by
    obtain ⟨k', h'⟩ := hs.forward k (by simp [hres])
    rw [hres] at h'
    obtain ⟨fl', hfl'⟩ := h'.of_resource
    exact ⟨k', fl', hfl'⟩

/-- Upgrade a `Sem.Sim` plus a bare forward clock witness `tgt (fFwd k) = .ok b` into a
full `SimClocked` retaining `R a b` via target clock monotonicity. -/
theorem ofSim_clock {α β : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hTgt : ClockMono tgt) (hs : Sim R fBwd src tgt)
    (hClk : ∀ k a, src k = .ok a → ∃ b, tgt (fFwd k) = .ok b) :
    SimClocked R fFwd fBwd src tgt :=
  ofSim hTgt hs fun k a ha => by
    obtain ⟨b, hb⟩ := hClk k a ha
    obtain ⟨k', h'⟩ := hs.forward k (by simp [ha])
    rw [ha] at h'
    generalize htk' : tgt k' = r at h'
    cases h' with
    | @ok _ b' hab =>
      have heq := hTgt.eq_of_ne_timeout (k := fFwd k) (k' := k') (by simp [hb]) (by simp [htk'])
      rw [hb, htk'] at heq
      cases Result.ok.inj heq
      exact ⟨b, hb, hab⟩
    | resource fl =>
      have heq := hTgt.eq_of_ne_timeout (k := fFwd k) (k' := k') (by simp [hb]) (by simp [htk'])
      rw [hb, htk'] at heq
      cases heq

/-- Extract a forward clock map from any `Sem.Sim` whose target never fails for a resource. -/
theorem exists_of_sim {α β : Type} {R : α → β → Prop} {fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (hTgt : ClockMono tgt) (hNoRes : NoResource tgt) (hs : Sim R fBwd src tgt) :
    ∃ fFwd : Nat → Nat, SimClocked R fFwd fBwd src tgt := by
  classical
  let P : Nat → Nat → Prop := fun k k' =>
    ∃ b, tgt k' = .ok b ∧ ∀ a, src k = .ok a → R a b
  let fFwd : Nat → Nat := fun k => if h : ∃ k', P k k' then Classical.choose h else 0
  refine ⟨fFwd, ofSim hTgt hs fun k a ha => ?_⟩
  have hex : ∃ k', P k k' := by
    obtain ⟨k', h'⟩ := hs.forward k (by simp [ha])
    rw [ha] at h'
    generalize htk' : tgt k' = r at h'
    cases h' with
    | @ok _ b hab =>
      refine ⟨k', b, htk', fun a' ha' => ?_⟩
      rw [ha] at ha'
      cases Result.ok.inj ha'
      exact hab
    | resource fl =>
      exact False.elim (hNoRes k' fl htk')
  have hspec : P k (fFwd k) := by
    simp only [fFwd, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  obtain ⟨b, hb, hR⟩ := hspec
  exact ⟨b, hb, hR a ha⟩

/-- Mapping both sides' values through functions that agree on `R`-related values. -/
theorem map_eq {α β γ : Type} {R : α → β → Prop} {fFwd fBwd : Nat → Nat}
    {src : Nat → Result α} {tgt : Nat → Result β}
    (h : SimClocked R fFwd fBwd src tgt) {g₁ : α → γ} {g₂ : β → γ}
    (hg : ∀ a b, R a b → g₁ a = g₂ b) :
    SimClocked Eq fFwd fBwd (fun k => (src k).map g₁) (fun k => (tgt k).map g₂) where
  fwd k c hc := by
    cases hsk : src k with
    | ok a =>
      simp only [hsk, Result.map, Result.bind_ok, Result.ok.injEq] at hc
      subst hc
      obtain ⟨b, hb, hab⟩ := h.fwd k a hsk
      exact ⟨g₂ b, by simp [hb, Result.map], hg a b hab⟩
    | timeout | resource _ | trap | stuck => simp [hsk, Result.map, Result.bind] at hc
  bwd k c hc := by
    cases htk : tgt k with
    | ok b =>
      simp only [htk, Result.map, Result.bind_ok, Result.ok.injEq] at hc
      subst hc
      rcases h.bwd k b htk with ⟨a, ha, hab⟩ | hst
      · exact .inl ⟨g₁ a, by simp [ha, Result.map], hg a b hab⟩
      · exact .inr (by simp [hst, Result.map, Result.bind])
    | timeout | resource _ | trap | stuck => simp [htk, Result.map, Result.bind] at hc
  bwdStuck k hst := by
    have htk : tgt k = .stuck := by
      cases h' : tgt k <;> simp_all [Result.map, Result.bind]
    have hsk := h.bwdStuck k htk
    simp [hsk, Result.map, Result.bind]
  bwdTrap k htr := by
    have htk : tgt k = .trap := by
      cases h' : tgt k <;> simp_all [Result.map, Result.bind]
    rcases h.bwdTrap k htk with hs | hs <;> simp [hs, Result.map, Result.bind]
  fwdTrap k htr := by
    have hsk : src k = .trap := by
      cases h' : src k <;> simp_all [Result.map, Result.bind]
    obtain ⟨k', h'⟩ := h.fwdTrap k hsk
    rcases h' with ht | ⟨fl, hr⟩
    · exact ⟨k', .inl (by simp [ht, Result.map, Result.bind])⟩
    · exact ⟨k', .inr ⟨fl, by simp [hr, Result.map, Result.bind]⟩⟩
  fwdRes k fl hres := by
    have hsk : src k = .resource fl := by
      cases h' : src k <;> simp_all [Result.map, Result.bind]
    obtain ⟨k', fl', h'⟩ := h.fwdRes k fl hsk
    exact ⟨k', fl', by simp [h', Result.map, Result.bind]⟩

end SimClocked

end IxCC.Sem

/-! ## Section 2: `Lam.run` Resource-Freedom and Internal Erasure Simulation -/

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Sim SimUpTo SimClocked SimClockedSafe NeverStuck NoResource Obs behaviour)

private theorem lam_primResult_ne_resource (K : Lam.Known) (p : Lam.Prim) (vs : List Lam.Val)
    (fl : Sem.Resource) : Lam.primResult K p vs ≠ .resource fl := by
  unfold Lam.primResult
  cases Lam.natArgs vs with
  | none =>
    cases p with
    | arr op => exact Src.ArrOp.eval_ne_resource (Lam.modelOf K) op vs fl
    | _ => simp [Lam.arrResult]
  | some ns =>
    dsimp only
    cases p.sem ns with
    | some r =>
      cases r with
      | nat _ => simp
      | bool b =>
        dsimp only
        split <;> simp
    | none =>
      cases p with
      | arr op => exact Src.ArrOp.eval_ne_resource (Lam.modelOf K) op vs fl
      | _ => simp [Lam.arrResult]

section
set_option linter.unusedSectionVars false

variable (P : Lam.Program) (fl : Sem.Resource) {k : Nat}
  (ihK : ∀ j < k, ∀ ρ t, Lam.eval P j ρ t ≠ .resource fl)
include ihK

private theorem lam_force_ne_resource_of (s : Lam.Slot) :
    Lam.force P k s ≠ .resource fl := by
  cases s with
  | val _ => simp [Lam.force]
  | name ρ' t =>
    cases k with
    | zero => simp [Lam.force]
    | succ j =>
      simp only [Lam.force]
      exact ihK j (Nat.lt_succ_self j) ρ' t

private theorem lam_apply_ne_resource_of (f : Lam.Val) (s : Lam.Slot) :
    Lam.apply P k f s ≠ .resource fl := by
  cases f with
  | clos ρ' b =>
    cases k with
    | zero => simp [Lam.apply]
    | succ j =>
      simp only [Lam.apply]
      exact ihK j (Nat.lt_succ_self j) (s :: ρ') b
  | lit _ | con _ _ | box => simp [Lam.apply]

mutual

private theorem lam_eval_ne_resource_of (ρ : Lam.Env) :
    ∀ t : Lam.Term, Lam.eval P k ρ t ≠ .resource fl
  | .var i => by
    unfold Lam.eval
    cases ρ[i]? with
    | none => simp
    | some s => exact lam_force_ne_resource_of P fl ihK s
  | .glob g => by
    unfold Lam.eval
    cases P.global? g with
    | none => simp
    | some gl =>
      cases k with
      | zero => simp
      | succ j => exact ihK j (Nat.lt_succ_self j) [] gl.body
  | .lam _ _ _ => by simp [Lam.eval]
  | .app f a m => by
    rw [Lam.eval]
    cases hfe : Lam.eval P k ρ f with
    | ok fv =>
      cases m with
      | strict =>
        cases hae : Lam.eval P k ρ a with
        | ok av => exact lam_apply_ne_resource_of P fl ihK fv (.val av)
        | timeout | trap | stuck => simp
        | resource r =>
          intro h; simp only [Result.resource.injEq] at h; subst r
          exact lam_eval_ne_resource_of ρ a hae
      | name => exact lam_apply_ne_resource_of P fl ihK fv (.name ρ a)
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_eval_ne_resource_of ρ f hfe
  | .letE _ v b => by
    rw [Lam.eval]
    cases hve : Lam.eval P k ρ v with
    | ok x => exact lam_eval_ne_resource_of (.val x :: ρ) b
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_eval_ne_resource_of ρ v hve
  | .con c fs => by
    rw [Lam.eval]
    cases hfe : Lam.evalList P k ρ fs with
    | ok vs => simp
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_evalList_ne_resource_of ρ fs hfe
  | .case s alts d => by
    rw [Lam.eval]
    cases hse : Lam.eval P k ρ s with
    | ok v =>
      dsimp only
      cases v.asCtor P.known with
      | none => simp
      | some pk => exact lam_evalAlts_ne_resource_of ρ pk.1 pk.2 d alts
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_eval_ne_resource_of ρ s hse
  | .proj c i s => by
    rw [Lam.eval]
    cases hse : Lam.eval P k ρ s with
    | ok v =>
      cases v with
      | con c' fs =>
        dsimp only
        split
        · cases fs[i]? <;> simp [Result.ofOption]
        · simp
      | lit _ | clos _ _ | box => simp
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_eval_ne_resource_of ρ s hse
  | .lit _ => by simp [Lam.eval]
  | .prim p args => by
    rw [Lam.eval]
    cases hae : Lam.evalList P k ρ args with
    | ok vs => exact lam_primResult_ne_resource P.known p vs fl
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_evalList_ne_resource_of ρ args hae
  | .tick b => by
    unfold Lam.eval
    cases k with
    | zero => simp
    | succ j => exact ihK j (Nat.lt_succ_self j) ρ b
  | .box => by simp [Lam.eval]
  | .trap => by simp [Lam.eval]
termination_by t => sizeOf t

private theorem lam_evalList_ne_resource_of (ρ : Lam.Env) :
    ∀ ts : List Lam.Term, Lam.evalList P k ρ ts ≠ .resource fl
  | [] => by simp [Lam.evalList]
  | t :: rest => by
    rw [Lam.evalList]
    cases hte : Lam.eval P k ρ t with
    | ok v =>
      cases hre : Lam.evalList P k ρ rest with
      | ok vs => simp
      | timeout | trap | stuck => simp
      | resource r =>
        intro h; simp only [Result.resource.injEq] at h; subst r
        exact lam_evalList_ne_resource_of ρ rest hre
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; subst r
      exact lam_eval_ne_resource_of ρ t hte
termination_by ts => sizeOf ts

private theorem lam_evalAlts_ne_resource_of (ρ : Lam.Env) (c : Key.CtorKey) (fs : List Lam.Val)
    (d : Option Lam.Term) :
    ∀ alts : List Lam.Alt, Lam.evalAlts P k ρ c fs alts d ≠ .resource fl
  | [] => by
    unfold Lam.evalAlts
    cases d with
    | none => simp
    | some t' => exact lam_eval_ne_resource_of ρ t'
  | .mk key n body :: rest => by
    unfold Lam.evalAlts
    split
    · exact lam_eval_ne_resource_of (fs.reverse.map .val ++ ρ) body
    · exact lam_evalAlts_ne_resource_of ρ c fs d rest
termination_by alts => sizeOf d + sizeOf alts

end
end

/-- `Lam.eval` never produces `.resource`. -/
theorem lam_eval_ne_resource (P : Lam.Program) (fl : Sem.Resource) :
    ∀ k, (∀ ρ t, Lam.eval P k ρ t ≠ .resource fl) ∧
         (∀ f s, Lam.apply P k f s ≠ .resource fl) ∧
         (∀ s, Lam.force P k s ≠ .resource fl) ∧
         (∀ ρ ts, Lam.evalList P k ρ ts ≠ .resource fl) ∧
         (∀ ρ c fs alts d, Lam.evalAlts P k ρ c fs alts d ≠ .resource fl) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have ih : ∀ j < k, ∀ ρ t, Lam.eval P j ρ t ≠ .resource fl := fun j hj => (ihK j hj).1
    exact ⟨fun ρ t => lam_eval_ne_resource_of P fl ih ρ t,
      fun f s => lam_apply_ne_resource_of P fl ih f s,
      fun s => lam_force_ne_resource_of P fl ih s,
      fun ρ ts => lam_evalList_ne_resource_of P fl ih ρ ts,
      fun ρ c fs alts d => lam_evalAlts_ne_resource_of P fl ih ρ c fs d alts⟩

private theorem lam_applyAll_ne_resource (P : Lam.Program) (k : Nat) (fl : Sem.Resource) :
    ∀ f ss, Lam.applyAll P k f ss ≠ .resource fl := by
  intro f ss
  induction ss generalizing f with
  | nil => simp [Lam.applyAll]
  | cons s rest ih =>
    unfold Lam.applyAll
    cases ha : Lam.apply P k f s with
    | ok v => exact ih v
    | timeout | trap | stuck => simp
    | resource r =>
      intro h; simp only [Result.resource.injEq] at h; rcases h with rfl
      exact (lam_eval_ne_resource P _ k).2.1 f s ha

/-- `Lam.run` never returns `.resource`. -/
theorem lam_run_ne_resource (P : Lam.Program) (g : Lam.GlobalId) (xs : List Lam.Val) :
    NoResource (fun k => Lam.run P k g xs) := by
  intro k fl
  dsimp only
  unfold Lam.run
  cases hg : Lam.eval P k [] (.glob g) with
  | ok f => exact lam_applyAll_ne_resource P k fl f (xs.map .val)
  | timeout | trap | stuck => simp
  | resource r =>
    intro h; simp only [Result.resource.injEq] at h; rcases h with rfl
    exact (lam_eval_ne_resource P _ k).1 [] (.glob g) hg

/-! ### Internal-Function Erasure Invariant (`GlobalsKeyOk`) -/

private structure LoopGlobalsKeyInv (s : Lam.Erase.St) : Prop where
  queued : ∀ p, p ∈ s.front ∨ p ∈ s.back → Lam.Erase.Proof.keyOf s p.1 = some p.2
  globs : ∀ g gl, s.globals.get? g = some gl → Lam.Erase.Proof.keyOf s gl.key = some g

private theorem loop_globalsKeyInv (I : Lam.Erase.Input) :
    ∀ (fuel : Nat) (s s' : Lam.Erase.St), (Lam.Erase.loop I fuel).run s = .ok ((), s') →
      LoopGlobalsKeyInv s → LoopGlobalsKeyInv s'
  | 0, s, s', e, _ => by
    unfold Lam.Erase.loop at e
    exact ((Lam.Erase.Proof.Sound.decline (Q := fun _ _ => False) s () s' e).2 (fun _ _ => True)
      fun _ _ _ => trivial).elim
  | fuel + 1, s, s', e, hinv => by
    unfold Lam.Erase.loop at e
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at e
    cases hf : s.front with
    | cons p rest =>
      obtain ⟨key, g⟩ := p
      rw [hf] at e
      dsimp only at e
      obtain ⟨_, s₁, e₁, e₂⟩ := Lam.Erase.Proof.Sound.bind_run e
      simp only [StateT.run_set] at e₁
      cases e₁
      obtain ⟨⟨body, res⟩, s₂, e₃, e₄⟩ := Lam.Erase.Proof.Sound.bind_run e₂
      obtain ⟨hg₂, -⟩ := Lam.Erase.Proof.sound_keyBody I key _ _ _ e₃
      obtain ⟨_, s₃, e₅, e₆⟩ := Lam.Erase.Proof.Sound.bind_run e₄
      simp only [StateT.run_modify] at e₅
      injection e₅ with e₅
      injection e₅ with _ e₅
      have hs₃ids : s₃.ids = s₂.ids := by rw [← e₅]
      have hs₃front : s₃.front = s₂.front := by rw [← e₅]
      have hs₃back : s₃.back = s₂.back := by rw [← e₅]
      have hs₃glob : s₃.globals = s₂.globals.insert g ⟨key, body, res⟩ := by rw [← e₅]
      have hk₃ : ∀ key', Lam.Erase.Proof.keyOf s₃ key' = Lam.Erase.Proof.keyOf s₂ key' := fun _ => by
        unfold Lam.Erase.Proof.keyOf; rw [hs₃ids]
      have hq : Lam.Erase.Proof.keyOf s key = some g :=
        hinv.queued (key, g) (.inl (by rw [hf]; exact List.mem_cons_self))
      have hinv₃ : LoopGlobalsKeyInv s₃ := by
        refine ⟨fun q hmem => ?_, fun g' gl' hgl' => ?_⟩
        · rw [hk₃]
          rw [hs₃front, hs₃back] at hmem
          rcases hmem with hfr | hbk
          · have hfr' : q ∈ s.front := by
              rw [hf]
              exact List.mem_cons_of_mem _ (by have h' := hfr; rw [hg₂.front] at h'; exact h')
            exact hg₂.keys _ _ (hinv.queued q (.inl hfr'))
          · rcases hg₂.backKeys q hbk with hbk' | hk
            · exact hg₂.keys _ _ (hinv.queued q (.inr hbk'))
            · exact hk
        · rw [hk₃]
          rw [hs₃glob] at hgl'
          by_cases hgg : g' = g
          · subst hgg
            rw [Src.NatMap.get?_insert_self, Option.some.injEq] at hgl'
            subst hgl'
            exact hg₂.keys key g' hq
          · rw [Src.NatMap.get?_insert_ne _ _ hgg, hg₂.globals] at hgl'
            exact hg₂.keys gl'.key g' (hinv.globs g' gl' hgl')
      exact loop_globalsKeyInv I fuel s₃ s' e₆ hinv₃
    | nil =>
      rw [hf] at e
      dsimp only at e
      cases hb : s.back with
      | nil =>
        rw [hb] at e
        simp only [StateT.run_pure] at e
        cases e
        exact hinv
      | cons p ps =>
        rw [hb] at e
        dsimp only at e
        obtain ⟨_, s₁, e₁, e₂⟩ := Lam.Erase.Proof.Sound.bind_run e
        simp only [StateT.run_set] at e₁
        cases e₁
        have hinv₁ : LoopGlobalsKeyInv { s with front := (p :: ps).reverse, back := [] } := by
          refine ⟨fun q hmem => ?_, hinv.globs⟩
          rcases hmem with hfr | hbk
          · exact hinv.queued q (.inr (by rw [hb]; exact List.mem_reverse.1 hfr))
          · cases hbk
        exact loop_globalsKeyInv I fuel _ s' e₂ hinv₁

/-- Every global emitted by `Lam.erase` maps back to its own `gl.key` in the erasure
key table `G := fun key g => keyOf s key = some g`. This enables `Lam.Erase.Proof.Setting.run_correct`
for arbitrary non-root internal helpers. -/
theorem erase_spec_internal {p : Src.Program} {ch : Src.Relevance.Checked} {L : Lam.Program}
    {st : Lam.Erase.Stats} (h : Lam.erase p ch = .ok (L, st)) :
    ∃ G : Key.GKey → Lam.GlobalId → Prop,
      Lam.Erase.Proof.ProgR (Lam.Erase.Input.ofProgram p ch) G L ∧
      L.known = (Lam.Erase.Input.ofProgram p ch).lamKnown ∧
      (∀ s', p.known.natSucc = some s' → (Lam.Erase.Input.ofProgram p ch).kept s' [] 0 = true) ∧
      ((Lam.Erase.Input.ofProgram p ch).hasArray = true →
        Lam.Erase.Proof.ArrayPinsOk (Lam.Erase.Input.ofProgram p ch)) ∧
      Lam.Erase.Proof.Forall2 (Lam.Erase.Proof.RootR (Lam.Erase.Input.ofProgram p ch) G)
        (Lam.Erase.Input.ofProgram p ch).roots L.roots ∧
      ∀ g gl, L.global? g = some gl → G gl.key g := by
  have hspec := Lam.Erase.Proof.erase_spec_run h
  obtain ⟨s', hrun', _, hprog, hknown, hsucc, harr, hroots⟩ := hspec
  have hLglobs : L.globals = s'.globals ∧ LoopGlobalsKeyInv s' := by
    have hUnf := h
    unfold Lam.erase at hUnf
    dsimp only at hUnf
    split at hUnf
    · cases hUnf
    split at hUnf
    · cases hUnf
    · next roots s hrun =>
      split at hUnf
      · cases hUnf
      simp only [Except.ok.injEq, Prod.mk.injEq] at hUnf
      obtain ⟨rfl, -⟩ := hUnf
      have hsEq : s' = s := by
        rw [hrun] at hrun'
        injection hrun' with hpair
        injection hpair with _ hs'
        exact hs'.symm
      subst hsEq
      refine ⟨rfl, ?_⟩
      have hbody : ∀ (s₀ : Lam.Erase.St), Lam.Erase.Proof.CtorsOnly {} s₀ →
          (do
            let roots ← List.mapM (Lam.Erase.rootId (Lam.Erase.Input.ofProgram p ch))
              (Lam.Erase.Input.ofProgram p ch).roots
            Lam.Erase.loop (Lam.Erase.Input.ofProgram p ch) Lam.Erase.loopFuel
            Lam.Erase.registerRows (Lam.Erase.Input.ofProgram p ch)
              ((Lam.Erase.Input.ofProgram p ch).roots.flatMap
                (Lam.Erase.resultCtors (Lam.Erase.Input.ofProgram p ch)))
            pure roots : Lam.Erase.M (List Lam.GlobalId)).run s₀ = .ok (roots, s') →
          LoopGlobalsKeyInv s' := by
        intro s₀ hco e
        obtain ⟨cs0, co0, rfl⟩ := hco
        obtain ⟨rs, s_r, er, e'⟩ := Lam.Erase.Proof.Sound.bind_run e
        obtain ⟨_, s_l, el, e''⟩ := Lam.Erase.Proof.Sound.bind_run e'
        obtain ⟨_, s_w, ew, ep⟩ := Lam.Erase.Proof.Sound.bind_run e''
        simp only [StateT.run_pure] at ep
        injection ep with ep
        injection ep with hrs hs
        subst hrs hs
        obtain ⟨cs, co, rfl⟩ := Lam.Erase.Proof.registerRows_ctorsOnly _ ew
        obtain ⟨hgr, -⟩ := Lam.Erase.Proof.Sound.mapM
          (P := fun c g G => Lam.Erase.Proof.RootR (Lam.Erase.Input.ofProgram p ch) G c g)
          (fun c _ => Lam.Erase.Proof.sound_rootId _ c) _ _ s_r er
        have hinv_r : LoopGlobalsKeyInv s_r := by
          refine ⟨fun q hmem => ?_, fun g gl hgl => ?_⟩
          · rcases hmem with hfr | hbk
            · rw [hgr.front] at hfr; cases hfr
            · rcases hgr.backKeys q hbk with hbk' | hk
              · cases hbk'
              · exact hk
          · rw [hgr.globals] at hgl
            cases hgl
        have hinv_l := loop_globalsKeyInv _ Lam.Erase.loopFuel s_r s_l el hinv_r
        exact ⟨hinv_l.queued, hinv_l.globs⟩
      have hmain : ∀ (s₀ : Lam.Erase.St), s₀ = {} →
          (do
            if (Lam.Erase.Input.ofProgram p ch).hasArray then
              unless (Lam.Erase.Input.ofProgram p ch).arrayPinsOkB do
                Lam.Erase.decline "erase-array"
                  "native array lowering requires pinned Array.mk, List, and Bool"
              Lam.Erase.registerArrayPins (Lam.Erase.Input.ofProgram p ch)
            let roots ← List.mapM (Lam.Erase.rootId (Lam.Erase.Input.ofProgram p ch))
              (Lam.Erase.Input.ofProgram p ch).roots
            Lam.Erase.loop (Lam.Erase.Input.ofProgram p ch) Lam.Erase.loopFuel
            Lam.Erase.registerRows (Lam.Erase.Input.ofProgram p ch)
              ((Lam.Erase.Input.ofProgram p ch).roots.flatMap
                (Lam.Erase.resultCtors (Lam.Erase.Input.ofProgram p ch)))
            pure roots : Lam.Erase.M (List Lam.GlobalId)).run s₀ = .ok (roots, s') →
          LoopGlobalsKeyInv s' := by
        intro s₀ h0 e
        subst h0
        by_cases hha : (Lam.Erase.Input.ofProgram p ch).hasArray = true
        · simp only [hha, ↓reduceIte] at e
          by_cases hpins : (Lam.Erase.Input.ofProgram p ch).arrayPinsOkB = true
          · simp only [hpins, ↓reduceIte] at e
            obtain ⟨_, s₁, e₁, e₂⟩ := Lam.Erase.Proof.Sound.bind_run e
            exact hbody s₁ (Lam.Erase.Proof.registerArrayPins_ctorsOnly _ e₁) e₂
          · simp only [hpins, Bool.false_eq_true, ↓reduceIte] at e
            exact ((Lam.Erase.Proof.Sound.decline_bind (Q := fun _ _ => False) _ _ _ e).2
              (fun _ _ => True) fun _ _ _ => trivial).elim
        · simp only [hha, Bool.false_eq_true, ↓reduceIte] at e
          exact hbody {} (Lam.Erase.Proof.CtorsOnly.refl {}) e
      unfold Lam.Erase.run at hrun
      dsimp only at hrun
      split at hrun
      · split at hrun
        · exact hmain {} rfl hrun
        · exact ((Lam.Erase.Proof.Sound.decline_bind (Q := fun _ _ => False) _ _ _ hrun).2
            (fun _ _ => True) fun _ _ _ => trivial).elim
      · exact hmain {} rfl hrun
  exact ⟨fun key g => Lam.Erase.Proof.keyOf s' key = some g, hprog, hknown, hsucc, harr, hroots,
    fun g gl hgl => hLglobs.2.globs g gl (by rw [← hLglobs.1]; exact hgl)⟩

/-- **Internal-function erasure simulation (`Src` → `Lam`)**: any constant `c : Src.CId`
whose erased global `gLam` appears in `L` with matching `.const` or `.wrapper` key
simulates `Src.run p · c srcArgs` via `Lam.run L · gLam lamArgs` with exact backward
clock `id`, without requiring `c ∈ p.roots` or `gLam ∈ L.roots`. -/
theorem lam_erase_internal_sim {p : Src.Program} {ch : Src.Relevance.Checked} {L : Lam.Program}
    {st : Lam.Erase.Stats} (h : Lam.erase p ch = .ok (L, st)) :
    ∃ G : Key.GKey → Lam.GlobalId → Prop,
      ∀ {c : Src.CId} {gLam : Lam.GlobalId} {gl : Lam.Global},
        L.global? gLam = some gl →
        (((Lam.Erase.Input.ofProgram p ch).deltaBody c).isSome = true ∧
          gl.key = .const c (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram p ch) c) ∨
         ∃ hd, (Lam.Erase.Input.ofProgram p ch).headOf c = some hd ∧
          gl.key = .wrapper hd (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram p ch) c)) →
        ∀ {srcArgs : List Src.Value} {lamArgs : List Lam.Val},
          Lam.Erase.Proof.Forall2 (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G) srcArgs lamArgs →
          Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G) id
            (fun k => Src.run p k c srcArgs) (fun k => Lam.run L k gLam lamArgs) := by
  obtain ⟨G, hprog, hknown, hsucc, harr, -, hglobs⟩ := erase_spec_internal h
  let S : Lam.Erase.Proof.Setting := ⟨p, ch, L, G, hprog, hknown, hsucc, harr⟩
  have hwf := Lam.Erase.Proof.erase_progWF h
  refine ⟨G, fun {c gLam gl} hgl hkey {srcArgs lamArgs} hargs => ?_⟩
  have hG : G gl.key gLam := hglobs gLam gl hgl
  have hRoot : Lam.Erase.Proof.RootR S.I S.G c gLam := by
    rcases hkey with ⟨hdb, hkeq⟩ | ⟨hd, hhd, hkeq⟩
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hdb
      exact .const hb (hkeq ▸ hG)
    · exact .wrapper hhd (hkeq ▸ hG)
  exact Lam.Erase.Proof.Setting.run_correct (S := S) hwf hRoot hargs

end IxCC.Recheck

/-! ## Section 3: Per-Global & Root `Sem.Sim` Across the ANF Middle End (`Lam → Anf`) -/

namespace IxCC.Anf

open IxCC.Sem (Result Behaviour ClockMono Sim SimUpTo later)
open IxCC.Anf.Rel (Pw)

private theorem sim_box_comp {α β γ : Type}
    {o₁ : α → Option BoxObs} {o₂ : β → Option BoxObs} {o₃ : γ → Option BoxObs}
    {f g : Nat → Nat} {c₁ : Nat → Result α} {c₂ : Nat → Result β} {c₃ : Nat → Result γ}
    (h₃ : ClockMono c₃)
    (h₁₂ : Sim (fun a b => o₁ a = o₂ b) f c₁ c₂)
    (h₂₃ : Sim (fun b c => o₂ b = o₃ c) g c₂ c₃) :
    Sim (fun a c => o₁ a = o₃ c) (fun k => f (g k)) c₁ c₃ :=
  (h₁₂.comp h₃ h₂₃).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

private theorem sim_stuck_any {α β : Type} {R : α → β → Prop} {f : Nat → Nat} (c₂ : Nat → Result β) :
    Sim R f (fun _ => (.stuck : Result α)) c₂ where
  forward _ _ := ⟨0, .stuck⟩
  timeout _ h := nomatch h

/-! ### Conversion (`Anf.convert`) for arbitrary strict globals and roots -/

private theorem convert_strict_value {S : Convert.Proof.Setting} {g : Lam.GlobalId} {nA : Nat}
    (hStrict : Convert.rootStrict S.L g = true) (hA : S.A.get? g = some nA) :
    Lam.ModesOk.hasName (((S.G.get? g).map (·.tele)).getD []) = false := by
  obtain ⟨gl, _, _, _, hgl, _, hgi, _, _, _, htele, _, _, _⟩ := S.glob hA
  simp only [Convert.rootStrict, hgl, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hStrict
  rw [hgi]
  simp only [Option.map_some, Option.getD_some, htele]
  rw [Convert.Proof.lam_telescope_eq] at hStrict
  exact hStrict.2

/-- Per-global `Anf.convert` simulation on non-empty first-order arguments (`fBwd = id`),
requiring only `g < L.size` and `Convert.rootStrict L g = true` (no `g ∈ L.roots`). -/
theorem convert_internal_simUpTo {S : Convert.Proof.Setting} {g : Lam.GlobalId}
    (hgLt : g < S.L.size) (hStrict : Convert.rootStrict S.L g = true)
    {xs : List Val} (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) (hne : xs ≠ []) (n : Nat) :
    SimUpTo S.V n (fun k => Lam.run S.L k g (xs.map lamOfFO)) (fun k => Anf.run S.Q k g xs) := by
  have hrun : ∀ k, Lam.run S.L k g (xs.map lamOfFO) =
      (Lam.eval S.L k [] (.glob g)).bind fun f =>
        Lam.applyAll S.L k f ((xs.map lamOfFO).map .val) := fun k => by
    unfold Lam.run; cases Lam.eval S.L k [] (.glob g) <;> rfl
  have hanf : ∀ k, Anf.run S.Q k g xs =
      (evalBind S.Q k [] (.glob g)).bind fun f => applyN S.Q k f xs := fun k => run_eq S.Q k g xs
  have hdense := (Pipeline.Proof.convert_unfold S.hconv).1
  obtain ⟨gl, hgl⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hdense g (List.mem_range.2 hgLt))
  have hA : S.A.get? g = some (Convert.telescope gl.body).1.length := Convert.Proof.arities_of hgl hgLt
  have hxs := firstOrderVals_convertVRs (A := S.A) (G := S.G) hfo
  have hlne : xs.map lamOfFO ≠ [] := by intro e; exact hne (List.map_eq_nil_iff.1 e)
  cases hnA : (Convert.telescope gl.body).1.length with
  | zero =>
    rw [hnA] at hA
    exact (SimUpTo.bind (evalBind_mono S.Q [] _) (fun f => applyN_mono S.Q f xs)
      (S.caf_value hA n [] [])
      fun v w hvw => S.appSim n hvw (Convert.Proof.Setting.argsR_vals S hxs [] 0 (fun _ _ => by simp))
        (by intro e; apply hlne; simpa using e)).congr hrun hanf
  | succ nn =>
    rw [hnA] at hA
    obtain ⟨body, ps', hL, w, hQ, hv⟩ := S.glob_value hA (convert_strict_value hStrict hA)
    obtain ⟨s, ss, hss⟩ : ∃ s ss, (xs.map lamOfFO).map Lam.Slot.val = s :: ss := by
      cases xs with
      | nil => exact absurd rfl hne
      | cons x xs' => exact ⟨_, _, rfl⟩
    refine (S.appSim n hv (Convert.Proof.Setting.argsR_vals S hxs [] 0 (fun _ _ => by simp))
      (by rw [hss]; simp)).congr (fun k => ?_) (fun k => by rw [hanf, hQ]; rfl)
    rw [hrun, hL]
    cases k with
    | zero =>
      rw [hss, Sem.later_zero, Lam.applyAll_cons, Convert.Proof.apply_clos_later, Sem.later_zero]; rfl
    | succ k => rw [Sem.later_succ, Result.bind_ok]

/-- Per-global `Anf.convert` simulation on arbitrary first-order arguments (`xs`),
with exact backward clock `id` for `xs ≠ []` and `(· + 1)` for `xs = []`,
without requiring `g ∈ L.roots`. -/
theorem convert_internal_sim_fo_box {L : Lam.Program} {Q : Program} (h : convert L = .ok Q)
    {g : Lam.GlobalId} (hgLt : g < L.size) (hStrict : Convert.rootStrict L g = true)
    (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Sim (fun v w => lamBoxObs v = anfBoxObs w) (if xs.isEmpty then (· + 1) else id)
      (fun k => Lam.run L k g (xs.map lamOfFO)) (fun k => Anf.run Q k g xs) := by
  obtain ⟨S, rfl, rfl⟩ := Convert.Proof.Setting.exists h
  cases xs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.map_nil]
    have hrun : ∀ k, Lam.run S.L k g [] = Lam.eval S.L k [] (.glob g) := fun k => by
      unfold Lam.run; cases Lam.eval S.L k [] (.glob g) <;> rfl
    have hanf : ∀ k, Anf.run S.Q k g [] = evalBind S.Q k [] (.glob g) := fun k => by
      rw [run_eq]
      cases evalBind S.Q k [] (.glob g) with
      | ok v => rw [Result.bind_ok, applyN_nil']
      | _ => rfl
    have hdense := (Pipeline.Proof.convert_unfold S.hconv).1
    obtain ⟨gl, hgl⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hdense g (List.mem_range.2 hgLt))
    have hA : S.A.get? g = some (Convert.telescope gl.body).1.length := Convert.Proof.arities_of hgl hgLt
    have hsim : Sim S.V (fun k => k + 1)
        (fun k => Lam.run S.L k g []) (fun k => Anf.run S.Q k g []) := by
      cases hnA : (Convert.telescope gl.body).1.length with
      | zero =>
        rw [hnA] at hA
        exact Sem.Sim.succ_of_id (Lam.run_mono S.L g [])
          ((SimUpTo.sim fun n => S.caf_value hA n [] []).congr hrun hanf)
      | succ nn =>
        rw [hnA] at hA
        obtain ⟨body, ps', hL, w, hQ, hv⟩ :=
          S.glob_value hA (convert_strict_value hStrict hA)
        refine ⟨fun k hk => ⟨0, ?_⟩, fun k ht => ?_⟩
        · rw [hrun, hL] at hk ⊢
          cases k with
          | zero => exact absurd rfl hk
          | succ k => rw [Sem.later_succ, hanf, hQ]; exact .ok hv
        · rw [hrun, hL, Sem.later_succ] at ht; cases ht
    exact hsim.mono fun _ _ hvr => convertVR_boxObs hvr
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact (SimUpTo.sim fun n =>
      convert_internal_simUpTo hgLt hStrict hfo (List.cons_ne_nil x rest) n).mono
      fun _ _ hvr => convertVR_boxObs hvr

/-- Root-indexed `Anf.convert` simulation on arbitrary first-order arguments (`xs`),
retaining the exact backward clock (`id` for `xs ≠ []`, `(· + 1)` for `xs = []`). -/
theorem convert_root_sim_fo_box {L : Lam.Program} {Q : Program} (h : convert L = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Sim (fun v w => lamBoxObs v = anfBoxObs w) (if xs.isEmpty then (· + 1) else id)
      (lamRunAt L idx (xs.map lamOfFO)) (runAt Q idx xs) := by
  obtain ⟨S, rfl, rfl⟩ := Convert.Proof.Setting.exists h
  unfold lamRunAt runAt
  rw [S.roots]
  cases hr : S.L.roots[idx]? with
  | none => exact sim_stuck_any _
  | some g =>
    have hmem : g ∈ S.L.roots := List.mem_of_getElem? hr
    have hvs := firstOrderVals_convertVRs (A := S.A) (G := S.G) hfo
    cases xs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.map_nil]
      exact (S.run_sim hmem hvs).mono fun _ _ hvr => convertVR_boxObs hvr
    | cons x rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact (SimUpTo.sim fun n =>
        S.run_simUpTo hmem hvs (by simp) n).mono fun _ _ hvr => convertVR_boxObs hvr

/-! ### Per-global `Sem.Sim` for Walk, Shrink, Inline, Specialize, Prune, Entry, Defun, Narrow, DeadParam -/

private theorem sim_box_refl (c : Nat → Result Val) :
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id c c :=
  Sim.refl (R := fun v w => anfBoxObs v = anfBoxObs w) (fun _ => rfl) c

theorem walkProof_global_sim_fo_box {P Q : Program} {Valid Xc}
    (H : WalkProof.Hyp P Q Valid Xc) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) := by
  have hxs := firstOrderVals_pw (R := WalkProof.WV Q Valid Xc)
    WalkProof.structural.lit WalkProof.structural.box
    (fun c fs h => WalkProof.structural.con c fs fs h) hfo
  exact (SimUpTo.sim fun n =>
    Rel.run_simUpTo WalkProof.structural (WalkProof.levels H n).2.2.2
      (WalkProof.levels H n).2.1 g hxs).mono fun _ _ h => walkWV_boxObs h

theorem walkProg_global_sim_fo_box {P Q : Program} {Valid} (H : WalkProof.WalkProg P Q Valid)
    (g : GlobalId) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) :=
  walkProof_global_sim_fo_box H.hyp g xs hfo

theorem globals_eq_sim_fo_box {P Q : Program} (hroots : Q.roots = P.roots)
    (hknown : Q.known = P.known) (hg : ∀ g, Q.global? g = P.global? g)
    (g : GlobalId) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) :=
  walkProg_global_sim_fo_box (Valid := fun _ _ _ _ => False)
    { roots := hroots, known := hknown
      globals := fun g' gd h => ⟨gd, by rw [hg, h], rfl, .inl rfl⟩
      suffix := fun _ _ _ _ _ _ h _ _ => h, cknown := fun _ _ _ _ h => h.elim
      cglob := fun _ _ _ _ h => h.elim, cbody := fun _ _ _ _ h => h.elim
      cdisp := fun _ _ _ _ h => h.elim, inl := fun _ _ _ _ _ h => h.elim
      noRed := fun _ _ _ _ h => h.elim } g xs hfo

private theorem shrink_iter_ps' (P0 : Program) (p : Shrink.Params) (gd : GDef) :
    ∀ j, (Shrink.Proof.iter P0 p gd j).ps = gd.ps
  | 0 => rfl
  | j + 1 => by simp only [Shrink.Proof.iter, Shrink.Proof.roundOr_ps, shrink_iter_ps' P0 p gd j]

private theorem shrink_stage_global_sim_fo_box {P0 : Program} {p : Shrink.Params}
    (h0 : P0.GlobalsBelow) {cert : Shrink.Cert} (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ i, Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P0 k g xs) (fun k => Anf.run (Shrink.Proof.stage P0 p cert i) k g xs)
  | 0 => sim_box_refl _
  | i + 1 =>
    sim_box_comp (Anf.run_mono _ g xs)
      (shrink_stage_global_sim_fo_box h0 g xs hfo i)
      (walkProg_global_sim_fo_box (Shrink.Proof.roundOn_walkProg (Shrink.Proof.stage_agree h0 i)) g xs hfo)

theorem shrink_global_sim_fo_box {P0 Q : Program} {p : Shrink.Params} {cert : Shrink.Cert}
    (h0 : P0.WF) (h : Shrink.run p cert P0 = .ok Q) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ Q.size = P0.size ∧ Q.arity? g = P0.arity? g ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P0 k g xs) (fun k => Anf.run Q k g xs) := by
  obtain ⟨hroots, hknown, hsize, hQ⟩ := Shrink.Proof.run_global h
  refine ⟨PassProof.wf_of_mapped hsize hQ h0, hsize, ?_, ?_⟩
  · unfold Program.arity?
    rw [hQ g]
    by_cases hlt : g < P0.size
    · simp only [hlt, ↓reduceIte]
      cases P0.global? g with
      | none => rfl
      | some gd => simp [GDef.arity, shrink_iter_ps']
    · simp only [hlt, ↓reduceIte]
      cases hg : P0.global? g with
      | none => rfl
      | some gd => exact absurd (h0.1 g gd hg) hlt
  · exact sim_box_comp (Anf.run_mono Q g xs)
      (shrink_stage_global_sim_fo_box h0.1 g xs hfo (cert.foldr max 0))
      (globals_eq_sim_fo_box (P := Shrink.Proof.stage P0 p cert (cert.foldr max 0))
        (by rw [hroots, (Shrink.Proof.stage_agree h0.1 _).roots])
        (by rw [hknown, (Shrink.Proof.stage_agree h0.1 _).known])
        (fun g' => by
          rw [hQ, Shrink.Proof.stage_global h0.1,
            Nat.min_eq_right (Shrink.Proof.getD_le_foldr cert g')])
        g xs hfo)

theorem inline_global_sim_fo_box {P Q : Program} {r : Inline.Round} {f : Walk.Fires}
    (h0 : P.WF) (h : Inline.round P r = .ok (Q, f)) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ Q.size = P.size ∧ Q.arity? g = P.arity? g ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) := by
  obtain ⟨hroots, hknown, hsize, hQ⟩ := Inline.Proof.round_global h
  refine ⟨PassProof.wf_of_mapped hsize hQ h0, hsize, ?_, ?_⟩
  · unfold Program.arity?
    rw [hQ g]
    by_cases hlt : g < P.size
    · simp only [hlt, ↓reduceIte]
      cases P.global? g with
      | none => rfl
      | some gd => simp [GDef.arity, (Inline.Proof.after_walked g gd).1]
    · simp only [hlt, ↓reduceIte]
      cases hg : P.global? g with
      | none => rfl
      | some gd => exact absurd (h0.1 g gd hg) hlt
  · exact walkProg_global_sim_fo_box (Valid := Inline.Proof.V P)
      { roots := hroots, known := hknown
        globals := fun g' gd hg =>
          ⟨Inline.Proof.after P r g' gd, by rw [hQ, ite_eq_left (h0.1 g' gd hg), hg]; rfl,
            Inline.Proof.after_walked g' gd⟩
        suffix := fun _ _ _ _ _ _ hV _ _ => hV
        cknown := fun _ _ _ _ hV => by rw [hV.1]
        cglob := fun _ _ _ _ hV _ => by rw [hV.1]
        cbody := fun _ _ _ _ hV _ _ => by rw [hV.1]
        cdisp := fun _ _ _ _ hV _ _ _ hgd _ => by rw [← hV.1]; exact hgd
        inl := fun _ _ _ _ _ hV => ⟨hV.1, rfl⟩
        noRed := fun _ _ _ _ hV => hV.2 } g xs hfo

theorem spec_global_sim_fo_box {P Q : Program} {cert : Specialize.Cert}
    (hw : P.WF) (h : Specialize.run cert P = .ok Q) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ (g < P.size → g < Q.size ∧ Q.arity? g = P.arity? g) ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) := by
  obtain ⟨st, hi, hQ⟩ := Specialize.Proof.run_inv hw h
  have hwQ : Q.WF := by rw [hQ]; exact hi.ok.1
  refine ⟨hwQ, fun hlt => ?_, walkProof_global_sim_fo_box (Specialize.Proof.hyp hw hi hQ) g xs hfo⟩
  obtain ⟨gd, hgd⟩ := hw.2 g hlt
  obtain ⟨gd', hQg, hps, -⟩ := Specialize.Proof.run_glob hw hi hQ hgd
  exact ⟨hwQ.1 g gd' hQg, by simp [Program.arity?, hgd, hQg, GDef.arity, hps]⟩

theorem prune_global_sim_fo_box {P : Program} (hw : P.WF) (g : GlobalId)
    (hReach : (Prune.reach P (Prune.Proof.fuelOf P) P.roots .leaf).contains g = true)
    (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Prune.run P).WF ∧
    (g < P.size →
      (Prune.Proof.renOf P).getD g g < (Prune.run P).size ∧
      (Prune.run P).arity? ((Prune.Proof.renOf P).getD g g) = P.arity? g) ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs)
      (fun k => Anf.run (Prune.run P) k ((Prune.Proof.renOf P).getD g g) xs) := by
  have hwQ : (Prune.run P).WF := (Prune.Proof.run_refines hw).1
  let X := Prune.Proof.setting hw.1 hw.2
  refine ⟨hwQ, fun hlt => ?_, ?_⟩
  · obtain ⟨gd, hgd⟩ := hw.2 g hlt
    have hQg : (Prune.run P).global? ((Prune.Proof.renOf P).getD g g) =
        some { gd with body := Prune.Exp.rename (Prune.Proof.renOf P) gd.body } :=
      X.glob g gd hReach hgd
    exact ⟨hwQ.1 _ _ hQg, by simp [Program.arity?, hgd, hQg, GDef.arity]⟩
  · have hxs := firstOrderVals_pw (R := Prune.Proof.RV X)
      Prune.Proof.base.lit Prune.Proof.base.box
      (fun c fs h => Prune.Proof.base.con c fs fs h) hfo
    refine (SimUpTo.sim (R := Prune.Proof.RV X) fun n => ?_).mono fun _ _ h => pruneRV_boxObs h
    obtain ⟨-, ha, -, hg⟩ := Prune.Proof.levels (X := X) n
    exact (SimUpTo.bind (evalBind_mono X.Q [] _) (fun f => applyN_mono X.Q f _)
      ((hg g hReach).congr (fun k => evalBind_glob X.P k [] g) (fun k => evalBind_glob X.Q k [] _))
      fun _ _ hfg => ha hfg hxs).congr (fun k => run_eq X.P k g _) (fun k => run_eq X.Q k _ _)

theorem entry_internal_sim_fo_box {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    E.WF ∧ (g < P.size → g < E.size ∧ E.arity? g = P.arity? g) ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run E k g xs) := by
  have hwE := Entry.Proof.run_wf hw h
  have L := Rel.Ident.level_ext (Entry.Proof.run_extends hw h)
  have hxs := firstOrderVals_pw (R := Rel.IdV)
    Rel.Ident.structural.lit Rel.Ident.structural.box
    (fun c fs h => Rel.Ident.structural.con c fs fs h) hfo
  refine ⟨hwE, fun hlt => ?_, (SimUpTo.sim fun N =>
    Rel.run_simUpTo Rel.Ident.structural (L N).glob (L N).app g hxs).mono
      fun _ _ h => idV_boxObs h⟩
  obtain ⟨gd, hgd⟩ := hw.2 g hlt
  have hEg := Entry.Proof.run_global_old hw h hgd
  exact ⟨hwE.1 g gd hEg, by simp [Program.arity?, hgd, hEg]⟩

theorem entry_root_sim_fo_box {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt E idx xs) := by
  have L := Rel.Ident.level_ext (Entry.Proof.run_extends hw h)
  have hxs := firstOrderVals_pw (R := Rel.IdV)
    Rel.Ident.structural.lit Rel.Ident.structural.box
    (fun c fs h => Rel.Ident.structural.con c fs fs h) hfo
  refine (SimUpTo.sim fun N => ?_).mono fun _ _ h => idV_boxObs h
  unfold runAt
  cases hr : E.roots[idx]? with
  | none =>
    have : P.roots[idx]? = none := by
      rw [List.getElem?_eq_none_iff] at hr ⊢
      rw [← Entry.Proof.run_roots_length h]; exact hr
    rw [this]; exact SimUpTo.stuck _
  | some r' =>
    obtain ⟨r, n, hp, hd, hcase⟩ := Entry.Proof.run_root h hr
    rw [hp]
    have hs := Rel.run_simUpTo Rel.Ident.structural (L N).glob (L N).app r hxs
    rcases hcase with ⟨-, rfl⟩ | he
    · exact hs
    · exact (SimUpTo.laterR (run_mono E r _) hs).congr (fun _ => rfl)
        (fun k => Entry.Proof.run_entry he rfl (hdecl n hd) k)

theorem defun_global_sim_fo_box {P Q : Program} {cap : Nat}
    (hw : P.WF) (h : Anf.defun P cap = .ok Q) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (har : ∀ gd, P.global? g = some gd → xs.length = gd.ps.length) :
    Q.WF ∧ (g < P.size → g < Q.size ∧ Q.arity? g = P.arity? g) ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) := by
  have hwQ := (Defun.Proof.step_correct hw h).1
  obtain ⟨X, hXP, hXQ, hX⟩ := Defun.Proof.run_valid hw.1 (Defun.Proof.defun_run h)
  subst hXP hXQ
  refine ⟨hwQ, fun hlt => ?_, ?_⟩
  · obtain ⟨gd, hgd⟩ := hw.2 g hlt
    obtain ⟨gd', hq, hps, -⟩ := hX.old g gd hgd
    exact ⟨hwQ.1 g gd' hq, by simp [Program.arity?, hgd, hq, GDef.arity, hps]⟩
  · have hxs : Pw (Defun.Proof.DV X) xs xs :=
      firstOrderVals_pw (fun _ => .lit) .box (fun _ _ h => .con (Defun.Proof.dvs_of_pw h)) hfo
    refine (SimUpTo.sim (R := Defun.Proof.DV X) fun n => ?_).mono fun _ _ h => defunDV_boxObs h
    refine SimUpTo.congr ?_ (fun k => run_eq X.P k g xs) (fun k => run_eq X.Q k g xs)
    cases hg : X.P.global? g with
    | none =>
      exact (SimUpTo.stuck _).congr (fun k => by rw [evalBind_glob, hg]; rfl) (fun _ => rfl)
    | some gd =>
      obtain ⟨gd', hq, hps, htr⟩ := hX.old g gd hg
      have hxl : xs.length = gd.ps.length := har gd hg
      by_cases hnil : gd.ps = []
      · have hps' : gd'.ps = [] := by rw [hps, hnil]
        have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hxl, hnil]; rfl)
        rw [hnil] at htr
        refine (SimUpTo.bind (d := fun f k => applyN X.P k f []) (d' := fun f k => applyN X.Q k f [])
          (ClockMono.later (eval_mono X.Q [] [] gd'.body)) (fun w => applyN_mono X.Q w [])
          (SimUpTo.later fun i _ => Defun.Proof.fund hX i htr (Nat.zero_le _) .nil .nil)
          fun v w hvw => (SimUpTo.ok hvw).congr (fun k => applyN_nil' X.P k v)
            (fun k => applyN_nil' X.Q k w)).congr (fun k => ?_) (fun k => ?_)
        · rw [evalBind_glob, hg, hxs0]
          show (globVal X.P k gd).bind _ = _
          rw [Defun.Proof.globVal_caf hnil]
        · rw [evalBind_glob, hq, hxs0]
          show (globVal X.Q k gd').bind _ = _
          rw [Defun.Proof.globVal_caf hps']
      · have hne' : gd'.ps ≠ [] := by rw [hps]; exact hnil
        have hN : 0 < gd.ps.length := List.length_pos_iff.2 hnil
        refine (SimUpTo.later fun i _ => Defun.Proof.fund hX i htr
          (by rw [List.length_append, List.length_reverse, hxl]; omega)
          (Defun.Proof.dvs_of_pw (hxs.reverse.append .nil)) .nil).congr
          (fun k => ?_) (fun k => ?_)
        · rw [evalBind_glob, hg]
          show (globVal X.P k gd).bind _ = _
          rw [Defun.Proof.globVal_fn hnil, Result.bind_ok, Defun.Proof.applyN_exact hxl hN]
        · rw [evalBind_glob, hq]
          show (globVal X.Q k gd').bind _ = _
          rw [Defun.Proof.globVal_fn hne', Result.bind_ok,
            Defun.Proof.applyN_exact (by rw [hxl, hps]) (by rw [hps]; exact hN)]

private theorem fo_closOk (a : Defun.Narrow.KAbs) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ClosOk a v
  | .lit l, _ => Defun.Narrow.Proof.ClosOk.lit a l
  | .box, _ => Defun.Narrow.Proof.ClosOk.box a
  | .con (.src s) fs, _ => Defun.Narrow.Proof.ClosOk.src a s fs
  | .con .arr _, _ => trivial
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h

private theorem fo_valOk (dc : Defun.Narrow.DecCert) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ValOk dc v
  | .lit l, _ => .lit l
  | .box, _ => .box
  | .con (.src s) fs, h => by
    have hfs := isFirstOrderVal_con_src.1 h
    exact .con (.src s) fs
      (fun _ v hv => fo_valOk dc v (hfs v (List.mem_of_getElem? hv)))
      (fun _ v hv => fo_closOk _ v (hfs v (List.mem_of_getElem? hv)))
  | .con .arr fs, h => by
    have hfs := isFirstOrderVal_con_arr.1 h
    exact .con .arr fs
      (fun _ v hv => fo_valOk dc v (hfs v (List.mem_of_getElem? hv)))
      (fun _ v hv => fo_closOk _ v (hfs v (List.mem_of_getElem? hv)))
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
termination_by v => v
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hv)
    simp only [Val.con.sizeOf_spec]
    omega

private theorem applyN_valOk_sim_box' {P Q : Program} {dc : Defun.Narrow.DecCert}
    {rflow : Defun.Narrow.KAbs} {n : Nat} {v w : Val}
    (hvw : Defun.Narrow.Proof.ValRel dc rflow v w) (xs : List Val) :
    SimUpTo (fun a b => anfBoxObs a = anfBoxObs b) n
      (fun k => applyN P k v xs) (fun k => applyN Q k w xs) := by
  obtain ⟨rfl, hv, _⟩ := hvw
  cases xs with
  | nil =>
    exact (SimUpTo.ok (R := fun a b => anfBoxObs a = anfBoxObs b) (v := v) (w := v) rfl).congr
      (fun k => applyN_nil' P k v) (fun k => applyN_nil' Q k v)
  | cons x rest =>
    refine (SimUpTo.stuck _).congr (fun k => applyN_not_clos P k v x rest hv.not_clos) (fun _ => rfl)

/-- Per-global `Defun.Narrow.run` simulation on first-order arguments, working for both
internal non-dispatcher functions (`Walk.isDispatchKey gd.key = false`) and roots (`g ∈ P.roots`). -/
theorem narrow_global_sim_fo_box {c : Defun.Narrow.Cert} {P : Program} (hw : P.WF)
    (g : GlobalId) (hAct : ∀ gd, P.global? g = some gd → Walk.isDispatchKey gd.key = false ∨ g ∈ P.roots)
    (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Defun.Narrow.run c P).WF ∧
    (g < P.size → g < (Defun.Narrow.run c P).size ∧ (Defun.Narrow.run c P).arity? g = P.arity? g) ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run (Defun.Narrow.run c P) k g xs) := by
  rcases Defun.Narrow.Proof.run_spec (c := c) hw with heq | ⟨_, hw', S, hcl⟩
  · rw [heq]; exact ⟨hw, fun hlt => ⟨hlt, rfl⟩, sim_box_refl _⟩
  · refine ⟨hw', fun hlt => ?_, SimUpTo.sim fun n => ?_⟩
    · obtain ⟨gd, hgd⟩ := hw.2 g hlt
      have har := hcl.arity g
      simp only [Program.arity?, hgd] at har
      obtain ⟨gd', hQg, -⟩ := Option.map_eq_some_iff.1 har
      exact ⟨hw'.1 g gd' hQg, hcl.arity g⟩
    · cases hPr : P.global? g with
      | none =>
        refine (SimUpTo.stuck _).congr (fun k => ?_) (fun _ => rfl)
        rw [run_eq, evalBind_glob, hPr]; rfl
      | some gd =>
        have hcall := Defun.Narrow.Proof.callOk_all hcl n
        have hActG : Walk.isDispatchKey gd.key = false ∨ S g :=
          (hAct gd hPr).imp id (fun hm => hcl.roots g hm)
        cases hps : gd.ps with
        | nil =>
          have hcaf := (hcall g gd hPr hActG).1 hps []
          refine (SimUpTo.bind (evalBind_mono _ [] (.glob g)) (fun w => applyN_mono _ w xs) hcaf
            fun v w hvw => applyN_valOk_sim_box' hvw xs).congr
            (fun k => run_eq P k g xs) (fun k => run_eq _ k g xs)
        | cons bm bms =>
          have hQgd : ∃ gd', (Defun.Narrow.run c P).global? g = some gd' ∧
              gd'.ps.length = (bm :: bms).length := by
            cases hdk : Walk.isDispatchKey gd.key with
            | false =>
              obtain ⟨gd', _, hQg, hps', _, _⟩ := hcl.nonDisp g gd hPr hdk
              exact ⟨gd', hQg, by rw [hps', hps]⟩
            | true =>
              have hSg : S g := hActG.elim (fun hf => by rw [hdk] at hf; cases hf) id
              obtain ⟨hQg, _⟩ := hcl.disp g gd hSg hPr hdk
              exact ⟨gd, hQg, by rw [hps]⟩
          obtain ⟨gd', hQr, hpslen'⟩ := hQgd
          have hpsEq : gd'.ps.length = gd.ps.length := by rw [hpslen', ← hps]
          cases hps' : gd'.ps with
          | nil => simp [hps'] at hpslen'
          | cons bm' bms' =>
            cases hxs : xs with
            | nil =>
              refine (SimUpTo.ok (v := Val.clos [] gd.ps.length gd.body [])
                (w := Val.clos [] gd'.ps.length gd'.body []) rfl).congr (fun k => ?_) (fun k => ?_)
              · rw [run_eq, evalBind_glob, hPr]; simp [Result.ofOption, globVal, hps, applyN_nil']
              · rw [run_eq, evalBind_glob, hQr]; simp [Result.ofOption, globVal, hps', applyN_nil']
            | cons x0 xrest =>
              by_cases hunder : (x0 :: xrest).length < gd.ps.length
              · have hunder' : (x0 :: xrest).length < gd'.ps.length := by rw [hpsEq]; exact hunder
                have hlt : xrest.length < bms.length := by simp [hps] at hunder; omega
                have hlt' : xrest.length < bms'.length := by simp [hps'] at hunder'; omega
                refine (SimUpTo.later fun _ _ => SimUpTo.ok
                  (v := Val.clos [] gd.ps.length gd.body (x0 :: xrest))
                  (w := Val.clos [] gd'.ps.length gd'.body (x0 :: xrest)) rfl).congr
                  (fun k => ?_) (fun k => ?_)
                · rw [run_eq, evalBind_glob, hPr]
                  simp [Result.ofOption, globVal, hps, applyN_clos, hlt]
                · rw [run_eq, evalBind_glob, hQr]
                  simp [Result.ofOption, globVal, hps', applyN_clos, hlt']
              · have hunder' : ¬ (x0 :: xrest).length < gd'.ps.length := by rw [hpsEq]; exact hunder
                let takeVs : List Val := (x0 :: xrest).take gd.ps.length
                let dropVs : List Val := (x0 :: xrest).drop gd.ps.length
                have htakeLen : takeVs.length = gd.ps.length := by
                  simp only [takeVs, List.length_take]; omega
                have htakeEq : (x0 :: xrest).take gd'.ps.length = takeVs := by
                  simp only [takeVs, hpsEq]
                have hdropEq : (x0 :: xrest).drop gd'.ps.length = dropVs := by
                  simp only [dropVs, hpsEq]
                have htakeOk : Defun.Narrow.Proof.EnvOk (Defun.Narrow.decode P c)
                    (Defun.Narrow.paramFlows P (Defun.Narrow.decode P c) g gd.ps.length) takeVs := by
                  intro i v hi
                  have hvInXs : v ∈ xs := by
                    rw [hxs]; exact List.mem_of_mem_take (List.mem_of_getElem? hi)
                  exact ⟨fo_valOk _ v (hfo v hvInXs), fo_closOk _ v (hfo v hvInXs)⟩
                have hnlt : ¬ xrest.length < bms.length := by simp [hps] at hunder; omega
                have hnlt' : ¬ xrest.length < bms'.length := by simp [hps'] at hunder'; omega
                have htk : (x0 :: xrest).take (bms.length + 1) = takeVs := by simp [takeVs, hps]
                have hdr : (x0 :: xrest).drop (bms.length + 1) = dropVs := by simp [dropVs, hps]
                have htk' : (x0 :: xrest).take (bms'.length + 1) = takeVs := by
                  rw [← htakeEq, hps']; rfl
                have hdr' : (x0 :: xrest).drop (bms'.length + 1) = dropVs := by
                  rw [← hdropEq, hps']; rfl
                refine (SimUpTo.later
                  (c₁ := fun k => (eval P k takeVs.reverse [] gd.body).bind fun v => applyN P (k + 1) v dropVs)
                  (c₂ := fun k => (eval (Defun.Narrow.run c P) k takeVs.reverse [] gd'.body).bind
                    fun v => applyN (Defun.Narrow.run c P) (k + 1) v dropVs)
                  fun m' _ => ?_).congr (fun k => ?_) (fun k => ?_)
                · have hbodySim : SimUpTo
                      (Defun.Narrow.Proof.ValRel (Defun.Narrow.decode P c)
                        (Defun.Narrow.retFlow (Defun.Narrow.decode P c) g)) m'
                      (fun k => eval P k takeVs.reverse [] gd.body)
                      (fun k => eval (Defun.Narrow.run c P) k takeVs.reverse [] gd'.body) := by
                    have hcm := Defun.Narrow.Proof.callOk_all hcl m'
                    cases hdk : Walk.isDispatchKey gd.key with
                    | false =>
                      obtain ⟨gd1, st', hQ1, _, hck, hu⟩ := hcl.nonDisp g gd hPr hdk
                      rw [hQr, Option.some.injEq] at hQ1; subst hQ1
                      exact Defun.Narrow.Proof.checkRewriteExp_sim hcl hcm gd.body (Nat.le_refl m')
                        (htakeOk.reverse (by rw [Defun.Narrow.Proof.paramFlows_length, htakeLen]))
                        (Defun.Narrow.Proof.PlainJEnv.nil P _ _ _ m') hck hu
                    | true =>
                      have hSg : S g := hActG.elim (fun hf => by rw [hdk] at hf; cases hf) id
                      obtain ⟨hQ1, u, hck, hu⟩ := hcl.disp g gd hSg hPr hdk
                      rw [hQr, Option.some.injEq] at hQ1; subst hQ1
                      exact Defun.Narrow.Proof.checkExpPlain_sim hcl hcm (Nat.le_refl m')
                        (htakeOk.reverse (by rw [Defun.Narrow.Proof.paramFlows_length, htakeLen]))
                        (Defun.Narrow.Proof.PlainJEnv.nil P _ _ _ m') hck hu
                  refine SimUpTo.bind (eval_mono _ takeVs.reverse [] gd'.body)
                    (fun w _ _ h => applyN_mono _ w dropVs (Nat.succ_le_succ h))
                    hbodySim fun v w hvw => ?_
                  obtain ⟨rfl, hv, _⟩ := hvw
                  cases hdrop : dropVs with
                  | nil =>
                    exact (SimUpTo.ok (R := fun a b => anfBoxObs a = anfBoxObs b) (v := v) (w := v) rfl).congr
                      (fun k => applyN_nil' P (k + 1) v)
                      (fun k => applyN_nil' _ (k + 1) v)
                  | cons d0 drest =>
                    refine (SimUpTo.stuck _).congr
                      (fun k => applyN_not_clos P (k + 1) v d0 drest hv.not_clos) (fun _ => rfl)
                · rw [run_eq, evalBind_glob, hPr]
                  simp only [Result.ofOption, Result.bind_ok, globVal, hps, List.length_cons,
                    applyN_clos, List.length_nil, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
                    Nat.add_lt_add_iff_right, hnlt, enter, List.nil_append, List.append_nil, htk, hdr]
                · rw [run_eq, evalBind_glob, hQr]
                  simp only [Result.ofOption, Result.bind_ok, globVal, hps', List.length_cons,
                    applyN_clos, List.length_nil, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
                    Nat.add_lt_add_iff_right, hnlt', enter, List.nil_append, List.append_nil, htk', hdr']

theorem deadParam_global_sim_fo_box {P : Program} (hw : P.WF) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (DeadParam.run P).WF ∧
    (g < P.size → g < (DeadParam.run P).size ∧ (DeadParam.run P).arity? g = P.arity? g) ∧
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id
      (fun k => Anf.run P k g xs) (fun k => Anf.run (DeadParam.run P) k g xs) := by
  rcases DeadParam.Proof.run_spec hw with heq | ⟨hw', hglob, harEq, _, _⟩
  · rw [heq]; exact ⟨hw, fun hlt => ⟨hlt, rfl⟩, sim_box_refl _⟩
  · let X : DeadParam.Proof.Setting :=
      { P, Q := DeadParam.run P, plan := _, known := (DeadParam.Proof.run_tables P).1, oldGlob := hglob }
    have hxs : Pw (DeadParam.Proof.DV X) xs xs :=
      firstOrderVals_pw (fun _ => .lit) .box (fun _ _ h => .con (DeadParam.Proof.of_pw h)) hfo
    refine ⟨hw', fun hlt => ?_, ?_⟩
    · obtain ⟨gd, hgd⟩ := hw.2 g hlt
      have har := harEq g hlt
      simp only [Program.arity?, hgd] at har
      obtain ⟨gd', hQg, -⟩ := Option.map_eq_some_iff.1 har
      exact ⟨hw'.1 g gd' hQg, harEq g hlt⟩
    · refine (SimUpTo.sim (R := DeadParam.Proof.DV X) fun n => ?_).mono fun _ _ h => deadParamDV_boxObs h
      exact (SimUpTo.bind (evalBind_mono X.Q [] (.glob g)) (fun w => applyN_mono X.Q w xs)
        (((DeadParam.Proof.levels X n).2.2.2 g).congr (fun k => evalBind_glob X.P k [] g)
          (fun k => evalBind_glob X.Q k [] g))
        fun _ _ hvw => (DeadParam.Proof.levels X n).2.1 hvw hxs).congr
        (fun k => run_eq X.P k g xs) (fun k => run_eq X.Q k g xs)

/-! ### Composed Root-Indexed `Sem.Sim` for `Pipeline.run` and `Pipeline.closures` -/

private theorem checkReachable_root_sim_fo_box {cap : Nat} {P P1 Q : Program}
    {idx : Nat} {xs : List Val} (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (h1 : P1.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt P1 idx xs))
    (h : Pipeline.checkReachable P1 cap = .ok Q) :
    Q.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs) := by
  rw [Pipeline.Proof.checkReachable_ok h]
  have hw2 := (Prune.Proof.run_refines h1.1).1
  refine ⟨hw2, sim_box_comp (runAt_mono (Prune.run P1) idx xs) h1.2 ?_⟩
  unfold runAt
  have hroots : (Prune.run P1).roots = P1.roots.map fun r => (Prune.Proof.renOf P1).getD r r := by
    rw [Prune.Proof.run_eq' P1]
  rw [hroots, List.getElem?_map]
  cases hr : P1.roots[idx]? with
  | none => exact sim_stuck_any _
  | some r =>
    simp only [Option.map_some]
    exact (prune_global_sim_fo_box h1.1 r
      ((Prune.Proof.run_seen h1.1.1).2 r (List.mem_of_getElem? hr)) xs hfo).2.2

private theorem step_root_sim_fo_box (p : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (s : Pipeline.Step) (P Q : Program), P.WF → s.run p P cap = .ok Q →
      Q.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs)
  | .shrink c, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok h
      cases Pipeline.Proof.checkGlobalNodes_ok hc
      obtain ⟨hroots, -, -, -⟩ := Shrink.Proof.run_global hs
      refine ⟨(Shrink.Proof.run_refines hw hs).1, ?_⟩
      unfold runAt; rw [hroots]
      cases P.roots[idx]? with
      | none => exact sim_stuck_any _
      | some r => exact (shrink_global_sim_fo_box hw hs r xs hfo).2.2.2
    · cases h
  | .inline r, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨⟨P1, f⟩, hround, hc⟩ := Lam.ModesOk.bind_ok h
      obtain ⟨hroots, -, -, -⟩ := Inline.Proof.round_global hround
      have h1 : P1.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt P1 idx xs) := by
        refine ⟨(Inline.Proof.round_refines hw hround).1, ?_⟩
        unfold runAt; rw [hroots]
        cases P.roots[idx]? with
        | none => exact sim_stuck_any _
        | some g => exact (inline_global_sim_fo_box hw hround g xs hfo).2.2.2
      exact checkReachable_root_sim_fo_box hfo h1 hc
    · cases h
  | .specialize cert, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    obtain ⟨P1, hspec, hc⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨st, hi, hP1⟩ := Specialize.Proof.run_inv hw hspec
    have h1 : P1.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt P1 idx xs) := by
      refine ⟨by rw [hP1]; exact hi.ok.1, ?_⟩
      unfold runAt; rw [hP1, hi.roots]
      cases P.roots[idx]? with
      | none => exact sim_stuck_any _
      | some g =>
        rw [← hP1]
        exact (spec_global_sim_fo_box hw hspec g xs hfo).2.2
    exact checkReachable_root_sim_fo_box hfo h1 hc
  | .prune, P, Q, hw, h => by
    simp only [Pipeline.Step.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨(Prune.Proof.run_refines hw).1, ?_⟩
    unfold runAt
    have hroots : (Prune.run P).roots = P.roots.map fun r => (Prune.Proof.renOf P).getD r r := by
      rw [Prune.Proof.run_eq' P]
    rw [hroots, List.getElem?_map]
    cases hr : P.roots[idx]? with
    | none => exact sim_stuck_any _
    | some r =>
      simp only [Option.map_some]
      exact (prune_global_sim_fo_box hw r
        ((Prune.Proof.run_seen hw.1).2 r (List.mem_of_getElem? hr)) xs hfo).2.2

private theorem steps_root_sim_fo_box (p : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (steps : List Pipeline.Step) (P Q : Program), P.WF →
      steps.foldlM (fun P s => s.run p P cap) P = .ok Q →
      Q.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs)
  | [], P, Q, hw, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hw, sim_box_refl _⟩
  | s :: rest, P, Q, hw, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hs1⟩ := step_root_sim_fo_box p idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hs2⟩ := steps_root_sim_fo_box p idx xs hfo rest P1 Q hw1 h2
    exact ⟨hw2, sim_box_comp (runAt_mono Q idx xs) hs1 hs2⟩

/-- Root-indexed `Anf.Pipeline.run` simulation preserving the exact backward clock
(`id` for `xs ≠ []`, `(· + 1)` for `xs = []`). -/
theorem Pipeline.Proof.run_sim_fo_box {cert : Pipeline.Cert} {L : Lam.Program} {Q : Program}
    {cap : Nat} (h : Pipeline.run cert L cap = .ok Q) (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Sim (fun v w => lamBoxObs v = anfBoxObs w) (if xs.isEmpty then (· + 1) else id)
      (lamRunAt L idx (xs.map lamOfFO)) (runAt Q idx xs) := by
  unfold Pipeline.run at h
  obtain ⟨P, h1, h2⟩ := Lam.ModesOk.bind_ok h
  obtain ⟨P0, h0, hc⟩ := Lam.ModesOk.bind_ok h1
  obtain ⟨L', hl, h0⟩ := Lam.ModesOk.bind_ok h0
  rw [← Pipeline.Proof.checkLamNodes_ok hl] at h0
  have hP : P = P0 := Pipeline.Proof.checkGlobalNodes_ok hc
  rw [hP] at h2
  have hconv := convert_root_sim_fo_box h0 idx xs hfo
  have hst := (steps_root_sim_fo_box cert.shrink idx xs hfo cert.steps P0 Q
    (Pipeline.Proof.convert_wf h0) h2).2
  exact sim_box_comp (runAt_mono Q idx xs) hconv hst

private theorem postStep_root_sim_fo_box (prm : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) (s : Pipeline.PostStep) (P Q : Program)
    (hw : P.WF) (h : s.run prm P cap = .ok Q) :
    Q.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs) := by
  cases s with
  | shrink c =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      obtain ⟨hroots, -, -, -⟩ := Shrink.Proof.run_global hs
      refine ⟨(Shrink.Proof.run_refines hw hs).1, ?_⟩
      unfold runAt; rw [hroots]
      cases P.roots[idx]? with
      | none => exact sim_stuck_any _
      | some r => exact (shrink_global_sim_fo_box hw hs r xs hfo).2.2.2
    · cases h
  | inline r =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨⟨P1, f⟩, hround, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      obtain ⟨hroots, -, -, -⟩ := Inline.Proof.round_global hround
      refine ⟨(Inline.Proof.round_refines hw hround).1, ?_⟩
      unfold runAt; rw [hroots]
      cases P.roots[idx]? with
      | none => exact sim_stuck_any _
      | some g => exact (inline_global_sim_fo_box hw hround g xs hfo).2.2.2
    · cases h
  | prune =>
    simp only [Pipeline.PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨(Prune.Proof.run_refines hw).1, ?_⟩
    unfold runAt
    have hroots : (Prune.run P).roots = P.roots.map fun r => (Prune.Proof.renOf P).getD r r := by
      rw [Prune.Proof.run_eq' P]
    rw [hroots, List.getElem?_map]
    cases hr : P.roots[idx]? with
    | none => exact sim_stuck_any _
    | some r =>
      simp only [Option.map_some]
      exact (prune_global_sim_fo_box hw r
        ((Prune.Proof.run_seen hw.1).2 r (List.mem_of_getElem? hr)) xs hfo).2.2
  | narrow c =>
    simp only [Pipeline.PostStep.run] at h
    have h1 : (Defun.Narrow.run c P).WF ∧
        Sim (fun v w => anfBoxObs v = anfBoxObs w) id
          (runAt P idx xs) (runAt (Defun.Narrow.run c P) idx xs) := by
      refine ⟨(Defun.Narrow.Proof.run_refines (c := c) hw).1, ?_⟩
      unfold runAt
      rw [(Defun.Narrow.Proof.run_tables c P).2.2]
      cases hr : P.roots[idx]? with
      | none => exact sim_stuck_any _
      | some r =>
        exact (narrow_global_sim_fo_box (c := c) hw r
          (fun _ _ => .inr (List.mem_of_getElem? hr)) xs hfo).2.2
    exact checkReachable_root_sim_fo_box hfo h1 h
  | deadParam =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    refine ⟨DeadParam.Proof.run_wf hw, ?_⟩
    unfold runAt
    rw [DeadParam.Proof.run_roots P]
    cases P.roots[idx]? with
    | none => exact sim_stuck_any _
    | some r => exact (deadParam_global_sim_fo_box hw r xs hfo).2.2

private theorem postSteps_root_sim_fo_box (prm : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (steps : List Pipeline.PostStep) (P Q : Program), P.WF →
      steps.foldlM (fun Q s => s.run prm Q cap) P = .ok Q →
      Q.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs)
  | [], P, Q, hw, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hw, sim_box_refl _⟩
  | s :: rest, P, Q, hw, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hs1⟩ := postStep_root_sim_fo_box prm idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hs2⟩ := postSteps_root_sim_fo_box prm idx xs hfo rest P1 Q hw1 h2
    exact ⟨hw2, sim_box_comp (runAt_mono Q idx xs) hs1 hs2⟩

private theorem runPost_root_sim_fo_box {pc : Pipeline.PostCert} {P Q : Program} {cap : Nat}
    (hw : P.WF) (h : Pipeline.runPost pc P cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs) := by
  unfold Pipeline.runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact ⟨hw, sim_box_refl _⟩
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · rw [Pipeline.Proof.checkGlobalNodes_ok h2]
      exact postSteps_root_sim_fo_box pc.shrink idx xs hfo (s :: rest) P P1 hw h1
    · cases h2

/-- Root-indexed `Anf.Pipeline.closures` simulation with exact backward clock `id`. -/
theorem Pipeline.Proof.closures_sim_fo_box {decl : List Nat} {P Q : Program}
    {post : Option Pipeline.PostCert} {cap : Nat}
    (hw : P.WF) (h : Pipeline.closures decl P post cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt P idx xs) (runAt Q idx xs) := by
  rcases Pipeline.Proof.closures_cases h with ⟨-, rfl⟩ | ⟨E, Q8, pc, he, h8, hr⟩
  · exact sim_box_refl _
  · have hwE := Entry.Proof.run_wf hw he
    have hE := entry_root_sim_fo_box hw he idx xs hfo hdecl
    have h8sim : Sim (fun v w => anfBoxObs v = anfBoxObs w) id (runAt E idx xs) (runAt Q8 idx xs) := by
      obtain ⟨X, hXP, hXQ, hX⟩ := Defun.Proof.run_valid hwE.1 (Defun.Proof.defun_run h8)
      unfold runAt
      rw [← hXQ, hX.roots, hXP]
      cases hrE : E.roots[idx]? with
      | none => exact sim_stuck_any _
      | some r =>
        have har : ∀ gd, E.global? r = some gd → xs.length = gd.ps.length := by
          intro gd hgE
          obtain ⟨_, n, -, hd, hcase⟩ := Entry.Proof.run_root he hrE
          rw [hdecl n hd]
          rcases hcase with ⟨ha, rfl⟩ | hnew
          · obtain ⟨gd0, hg0, hn⟩ := Option.map_eq_some_iff.1 ha
            rw [Entry.Proof.run_global_old hw he hg0, Option.some.injEq] at hgE
            subst hgE; exact hn.symm
          · rw [hnew, Option.some.injEq] at hgE
            subst hgE; simp [Entry.entryDef]
        rw [hXQ]
        exact (defun_global_sim_fo_box hwE h8 r xs hfo har).2.2
    have hw8 := (Defun.Proof.step_correct hwE h8).1
    have hpost := (runPost_root_sim_fo_box hw8 hr idx xs hfo).2
    exact sim_box_comp (runAt_mono Q idx xs) (sim_box_comp (runAt_mono Q8 idx xs) hE h8sim) hpost

/-! ### Computable Internal-Global Tracker Across `Pipeline.run` and `Pipeline.closures` -/

/-- Track an internal global `g` across one `Pipeline.Step`, updating `g` through
`Prune.Proof.renOf` whenever pruning / `checkReachable` runs. -/
def trackAnfStep (p : Shrink.Params) (cap : Nat) (s : Pipeline.Step) (P : Program) (g : GlobalId) :
    Option (Program × GlobalId) :=
  match s with
  | .shrink c =>
    if c.length ≤ P.size then
      match Shrink.run p c P >>= fun Q => Pipeline.checkGlobalNodes Q cap with
      | .ok Q => some (Q, g)
      | .error _ => none
    else none
  | .inline r =>
    if r.length ≤ P.size then
      match Inline.round P r with
      | .ok (P1, _) =>
        if (Prune.reach P1 (Prune.Proof.fuelOf P1) P1.roots .leaf).contains g then
          match Pipeline.checkReachable P1 cap with
          | .ok Q => some (Q, (Prune.Proof.renOf P1).getD g g)
          | .error _ => none
        else none
      | .error _ => none
    else none
  | .specialize c =>
    match Specialize.run c P with
    | .ok P1 =>
      if (Prune.reach P1 (Prune.Proof.fuelOf P1) P1.roots .leaf).contains g then
        match Pipeline.checkReachable P1 cap with
        | .ok Q => some (Q, (Prune.Proof.renOf P1).getD g g)
        | .error _ => none
      else none
    | .error _ => none
  | .prune =>
    if (Prune.reach P (Prune.Proof.fuelOf P) P.roots .leaf).contains g then
      some (Prune.run P, (Prune.Proof.renOf P).getD g g)
    else none

/-- Track an internal global `g` across a list of `Pipeline.Step`s. -/
def trackAnfSteps (p : Shrink.Params) (cap : Nat) :
    List Pipeline.Step → Program → GlobalId → Option (Program × GlobalId)
  | [], P, g => some (P, g)
  | s :: rest, P, g =>
    match trackAnfStep p cap s P g with
    | some (P1, g1) => trackAnfSteps p cap rest P1 g1
    | none => none

/-- Track an internal global `g` across one `Pipeline.PostStep`, checking that `g` is
non-dispatcher before P9 `narrow` and reachable before `prune`. -/
def trackPostStep (p : Shrink.Params) (cap : Nat) (s : Pipeline.PostStep) (P : Program) (g : GlobalId) :
    Option (Program × GlobalId) :=
  match s with
  | .shrink c =>
    if c.length ≤ P.size then
      match Shrink.run p c P >>= fun Q => Pipeline.checkGlobalNodes Q cap with
      | .ok Q => some (Q, g)
      | .error _ => none
    else none
  | .inline r =>
    if r.length ≤ P.size then
      match Inline.round P r >>= fun x => Pipeline.checkGlobalNodes x.1 cap with
      | .ok Q => some (Q, g)
      | .error _ => none
    else none
  | .prune =>
    if (Prune.reach P (Prune.Proof.fuelOf P) P.roots .leaf).contains g then
      some (Prune.run P, (Prune.Proof.renOf P).getD g g)
    else none
  | .narrow c =>
    match P.global? g with
    | some gd =>
      if !Walk.isDispatchKey gd.key then
        let P1 := Defun.Narrow.run c P
        if (Prune.reach P1 (Prune.Proof.fuelOf P1) P1.roots .leaf).contains g then
          match Pipeline.checkReachable P1 cap with
          | .ok Q => some (Q, (Prune.Proof.renOf P1).getD g g)
          | .error _ => none
        else none
      else none
    | none => none
  | .deadParam =>
    match Pipeline.checkGlobalNodes (DeadParam.run P) cap with
    | .ok Q => some (Q, g)
    | .error _ => none

/-- Track an internal global `g` across a list of `Pipeline.PostStep`s. -/
def trackPostSteps (p : Shrink.Params) (cap : Nat) :
    List Pipeline.PostStep → Program → GlobalId → Option (Program × GlobalId)
  | [], P, g => some (P, g)
  | s :: rest, P, g =>
    match trackPostStep p cap s P g with
    | some (P1, g1) => trackPostSteps p cap rest P1 g1
    | none => none

/-- Track an internal global `g` across `Pipeline.runPost`. -/
def trackRunPost (pc : Pipeline.PostCert) (P : Program) (cap : Nat) (g : GlobalId) :
    Option (Program × GlobalId) :=
  match pc.steps with
  | [] =>
    match Pipeline.checkGlobalNodes P cap with
    | .ok Q => some (Q, g)
    | .error _ => none
  | _ :: _ =>
    match trackPostSteps pc.shrink cap pc.steps P g with
    | some (Q, g') =>
      if firstOrder Q then
        match Pipeline.checkGlobalNodes Q cap with
        | .ok Q' => some (Q', g')
        | .error _ => none
      else none
    | none => none

/-- Track an internal global `g` across `Pipeline.closures`. -/
def trackClosures (decl : List Nat) (P : Program) (post : Option Pipeline.PostCert) (cap : Nat)
    (g : GlobalId) : Option (Program × GlobalId) :=
  if Pipeline.plain decl P then some (P, g)
  else
    match Entry.run decl P with
    | .error _ => none
    | .ok E =>
      match Anf.defun E cap with
      | .error _ => none
      | .ok Q8 =>
        let pc := match post with
          | some c => if E.size == c.baseSize then c else Pipeline.producePost E.size Q8 cap
          | none => Pipeline.producePost E.size Q8 cap
        trackRunPost pc Q8 cap g

private theorem trackAnfStep_sound {p : Shrink.Params} {cap : Nat} {s : Pipeline.Step}
    {P Q Qt : Program} {g g' : GlobalId}
    (hw : P.WF) (hlt : g < P.size)
    (hrun : s.run p P cap = .ok Q) (htr : trackAnfStep p cap s P g = some (Qt, g')) :
    Qt = Q ∧ Q.WF ∧ g' < Q.size ∧ Q.arity? g' = P.arity? g ∧
    ∀ xs, (∀ v ∈ xs, isFirstOrderVal v = true) →
      Sim (fun v w => anfBoxObs v = anfBoxObs w) id
        (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g' xs) := by
  cases s with
  | shrink c =>
    simp only [Pipeline.Step.run] at hrun
    simp only [trackAnfStep] at htr
    split at hrun
    · rename_i hle
      simp only [hle, ↓reduceIte] at htr
      rw [hrun] at htr
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨rfl, rfl⟩ := htr
      obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok hrun
      cases Pipeline.Proof.checkGlobalNodes_ok hc
      have h0 := shrink_global_sim_fo_box hw hs g [] (fun _ h => by cases h)
      exact ⟨rfl, h0.1, by rw [h0.2.1]; exact hlt, h0.2.2.1,
        fun xs hfo => (shrink_global_sim_fo_box hw hs g xs hfo).2.2.2⟩
    · cases hrun
  | inline r =>
    simp only [Pipeline.Step.run] at hrun
    simp only [trackAnfStep] at htr
    split at hrun
    · rename_i hle
      simp only [hle, ↓reduceIte] at htr
      obtain ⟨⟨P1, f⟩, hround, hc⟩ := Lam.ModesOk.bind_ok hrun
      rw [hround] at htr
      dsimp only at htr
      split at htr
      · rename_i hreach
        rw [hc] at htr
        simp only [Option.some.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, rfl⟩ := htr
        have h1 := inline_global_sim_fo_box hw hround g [] (fun _ h => by cases h)
        have hlt1 : g < P1.size := by rw [h1.2.1]; exact hlt
        rw [Pipeline.Proof.checkReachable_ok hc]
        have h2 := prune_global_sim_fo_box h1.1 g hreach [] (fun _ h => by cases h)
        exact ⟨rfl, h2.1, (h2.2.1 hlt1).1, (h2.2.1 hlt1).2.trans h1.2.2.1, fun xs hfo =>
          sim_box_comp (Anf.run_mono _ _ xs)
            (inline_global_sim_fo_box hw hround g xs hfo).2.2.2
            (prune_global_sim_fo_box h1.1 g hreach xs hfo).2.2⟩
      · cases htr
    · cases hrun
  | specialize c =>
    simp only [Pipeline.Step.run] at hrun
    simp only [trackAnfStep] at htr
    obtain ⟨P1, hspec, hc⟩ := Lam.ModesOk.bind_ok hrun
    rw [hspec] at htr
    dsimp only at htr
    split at htr
    · rename_i hreach
      rw [hc] at htr
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨rfl, rfl⟩ := htr
      have h1 := spec_global_sim_fo_box hw hspec g [] (fun _ h => by cases h)
      have hlt1 : g < P1.size := (h1.2.1 hlt).1
      rw [Pipeline.Proof.checkReachable_ok hc]
      have h2 := prune_global_sim_fo_box h1.1 g hreach [] (fun _ h => by cases h)
      exact ⟨rfl, h2.1, (h2.2.1 hlt1).1, (h2.2.1 hlt1).2.trans (h1.2.1 hlt).2, fun xs hfo =>
        sim_box_comp (Anf.run_mono _ _ xs)
          (spec_global_sim_fo_box hw hspec g xs hfo).2.2
          (prune_global_sim_fo_box h1.1 g hreach xs hfo).2.2⟩
    · cases htr
  | prune =>
    simp only [Pipeline.Step.run, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun
    simp only [trackAnfStep] at htr
    split at htr
    · rename_i hreach
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨rfl, rfl⟩ := htr
      have h2 := prune_global_sim_fo_box hw g hreach [] (fun _ h => by cases h)
      exact ⟨rfl, h2.1, (h2.2.1 hlt).1, (h2.2.1 hlt).2, fun xs hfo =>
        (prune_global_sim_fo_box hw g hreach xs hfo).2.2⟩
    · cases htr

private theorem trackAnfSteps_sound {p : Shrink.Params} {cap : Nat} :
    ∀ (steps : List Pipeline.Step) {P Q Qt : Program} {g g' : GlobalId},
      P.WF → g < P.size →
      steps.foldlM (fun P s => s.run p P cap) P = .ok Q →
      trackAnfSteps p cap steps P g = some (Qt, g') →
      Qt = Q ∧ Q.WF ∧ g' < Q.size ∧ Q.arity? g' = P.arity? g ∧
      ∀ xs, (∀ v ∈ xs, isFirstOrderVal v = true) →
        Sim (fun v w => anfBoxObs v = anfBoxObs w) id
          (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g' xs)
  | [], P, Q, Qt, g, g', hw, hlt, hrun, htr => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun
    simp only [trackAnfSteps, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨rfl, rfl⟩ := htr
    exact ⟨rfl, hw, hlt, rfl, fun _ _ => sim_box_refl _⟩
  | s :: rest, P, Q, Qt, g, g', hw, hlt, hrun, htr => by
    simp only [List.foldlM_cons] at hrun
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok hrun
    simp only [trackAnfSteps] at htr
    cases ht1 : trackAnfStep p cap s P g with
    | none => rw [ht1] at htr; cases htr
    | some pg1 =>
      obtain ⟨Pt1, g1⟩ := pg1
      rw [ht1] at htr
      obtain ⟨rfl, hw1, hlt1, har1, hsim1⟩ := trackAnfStep_sound hw hlt h1 ht1
      obtain ⟨rfl, hw2, hlt2, har2, hsim2⟩ := trackAnfSteps_sound rest hw1 hlt1 h2 htr
      exact ⟨rfl, hw2, hlt2, har2.trans har1, fun xs hfo =>
        sim_box_comp (Anf.run_mono _ g' xs) (hsim1 xs hfo) (hsim2 xs hfo)⟩

private theorem trackPostStep_sound {p : Shrink.Params} {cap : Nat} {s : Pipeline.PostStep}
    {P Q Qt : Program} {g g' : GlobalId}
    (hw : P.WF) (hlt : g < P.size)
    (hrun : s.run p P cap = .ok Q) (htr : trackPostStep p cap s P g = some (Qt, g')) :
    Qt = Q ∧ Q.WF ∧ g' < Q.size ∧ Q.arity? g' = P.arity? g ∧
    ∀ xs, (∀ v ∈ xs, isFirstOrderVal v = true) →
      Sim (fun v w => anfBoxObs v = anfBoxObs w) id
        (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g' xs) := by
  cases s with
  | shrink c =>
    simp only [Pipeline.PostStep.run] at hrun
    simp only [trackPostStep] at htr
    split at hrun
    · rename_i hle
      simp only [hle, ↓reduceIte] at htr
      rw [hrun] at htr
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨rfl, rfl⟩ := htr
      obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok hrun
      cases Pipeline.Proof.checkGlobalNodes_ok hc
      have h0 := shrink_global_sim_fo_box hw hs g [] (fun _ h => by cases h)
      exact ⟨rfl, h0.1, by rw [h0.2.1]; exact hlt, h0.2.2.1,
        fun xs hfo => (shrink_global_sim_fo_box hw hs g xs hfo).2.2.2⟩
    · cases hrun
  | inline r =>
    simp only [Pipeline.PostStep.run] at hrun
    simp only [trackPostStep] at htr
    split at hrun
    · rename_i hle
      simp only [hle, ↓reduceIte] at htr
      rw [hrun] at htr
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨rfl, rfl⟩ := htr
      obtain ⟨⟨P1, f⟩, hround, hc⟩ := Lam.ModesOk.bind_ok hrun
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      have h0 := inline_global_sim_fo_box hw hround g [] (fun _ h => by cases h)
      exact ⟨rfl, h0.1, by rw [h0.2.1]; exact hlt, h0.2.2.1,
        fun xs hfo => (inline_global_sim_fo_box hw hround g xs hfo).2.2.2⟩
    · cases hrun
  | prune =>
    simp only [Pipeline.PostStep.run, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun
    simp only [trackPostStep] at htr
    split at htr
    · rename_i hreach
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨rfl, rfl⟩ := htr
      have h2 := prune_global_sim_fo_box hw g hreach [] (fun _ h => by cases h)
      exact ⟨rfl, h2.1, (h2.2.1 hlt).1, (h2.2.1 hlt).2, fun xs hfo =>
        (prune_global_sim_fo_box hw g hreach xs hfo).2.2⟩
    · cases htr
  | narrow c =>
    simp only [Pipeline.PostStep.run] at hrun
    simp only [trackPostStep] at htr
    cases hPg : P.global? g with
    | none => rw [hPg] at htr; cases htr
    | some gd =>
      rw [hPg] at htr
      dsimp only at htr
      split at htr
      · rename_i hnd
        split at htr
        · rename_i hreach
          rw [hrun] at htr
          simp only [Option.some.injEq, Prod.mk.injEq] at htr
          obtain ⟨rfl, rfl⟩ := htr
          have hnd' : Walk.isDispatchKey gd.key = false := by
            cases hd : Walk.isDispatchKey gd.key <;> simp_all
          have hAct : ∀ gd', P.global? g = some gd' → Walk.isDispatchKey gd'.key = false ∨ g ∈ P.roots := by
            intro gd' hg'
            rw [hPg, Option.some.injEq] at hg'
            subst hg'
            exact .inl hnd'
          have h0 := narrow_global_sim_fo_box (c := c) hw g hAct [] (fun _ h => by cases h)
          have hlt1 : g < (Defun.Narrow.run c P).size := (h0.2.1 hlt).1
          rw [Pipeline.Proof.checkReachable_ok hrun]
          have h2 := prune_global_sim_fo_box h0.1 g hreach [] (fun _ h => by cases h)
          exact ⟨rfl, h2.1, (h2.2.1 hlt1).1, (h2.2.1 hlt1).2.trans (h0.2.1 hlt).2, fun xs hfo =>
            sim_box_comp (Anf.run_mono _ _ xs)
              (narrow_global_sim_fo_box (c := c) hw g hAct xs hfo).2.2
              (prune_global_sim_fo_box h0.1 g hreach xs hfo).2.2⟩
        · cases htr
      · cases htr
  | deadParam =>
    simp only [Pipeline.PostStep.run] at hrun
    have hEq := Pipeline.Proof.checkGlobalNodes_ok hrun
    simp only [trackPostStep] at htr
    rw [hrun] at htr
    simp only [Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨rfl, rfl⟩ := htr
    rw [hEq]
    have h0 := deadParam_global_sim_fo_box hw g [] (fun _ h => by cases h)
    exact ⟨rfl, h0.1, (h0.2.1 hlt).1, (h0.2.1 hlt).2, fun xs hfo =>
      (deadParam_global_sim_fo_box hw g xs hfo).2.2⟩

private theorem trackPostSteps_sound {p : Shrink.Params} {cap : Nat} :
    ∀ (steps : List Pipeline.PostStep) {P Q Qt : Program} {g g' : GlobalId},
      P.WF → g < P.size →
      steps.foldlM (fun P s => s.run p P cap) P = .ok Q →
      trackPostSteps p cap steps P g = some (Qt, g') →
      Qt = Q ∧ Q.WF ∧ g' < Q.size ∧ Q.arity? g' = P.arity? g ∧
      ∀ xs, (∀ v ∈ xs, isFirstOrderVal v = true) →
        Sim (fun v w => anfBoxObs v = anfBoxObs w) id
          (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g' xs)
  | [], P, Q, Qt, g, g', hw, hlt, hrun, htr => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun
    simp only [trackPostSteps, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨rfl, rfl⟩ := htr
    exact ⟨rfl, hw, hlt, rfl, fun _ _ => sim_box_refl _⟩
  | s :: rest, P, Q, Qt, g, g', hw, hlt, hrun, htr => by
    simp only [List.foldlM_cons] at hrun
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok hrun
    simp only [trackPostSteps] at htr
    cases ht1 : trackPostStep p cap s P g with
    | none => rw [ht1] at htr; cases htr
    | some pg1 =>
      obtain ⟨Pt1, g1⟩ := pg1
      rw [ht1] at htr
      obtain ⟨rfl, hw1, hlt1, har1, hsim1⟩ := trackPostStep_sound hw hlt h1 ht1
      obtain ⟨rfl, hw2, hlt2, har2, hsim2⟩ := trackPostSteps_sound rest hw1 hlt1 h2 htr
      exact ⟨rfl, hw2, hlt2, har2.trans har1, fun xs hfo =>
        sim_box_comp (Anf.run_mono _ g' xs) (hsim1 xs hfo) (hsim2 xs hfo)⟩

private theorem trackRunPost_sound {pc : Pipeline.PostCert} {P Q Qt : Program} {cap : Nat}
    {g g' : GlobalId} (hw : P.WF) (hlt : g < P.size)
    (hrun : Pipeline.runPost pc P cap = .ok Q) (htr : trackRunPost pc P cap g = some (Qt, g')) :
    Qt = Q ∧ Q.WF ∧ g' < Q.size ∧ Q.arity? g' = P.arity? g ∧
    ∀ xs, (∀ v ∈ xs, isFirstOrderVal v = true) →
      Sim (fun v w => anfBoxObs v = anfBoxObs w) id
        (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g' xs) := by
  unfold Pipeline.runPost at hrun
  unfold trackRunPost at htr
  cases hs : pc.steps with
  | nil =>
    rw [hs] at hrun htr
    dsimp only at hrun htr
    rw [hrun] at htr
    simp only [Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨rfl, rfl⟩ := htr
    rw [Pipeline.Proof.checkGlobalNodes_ok hrun]
    exact ⟨rfl, hw, hlt, rfl, fun _ _ => sim_box_refl _⟩
  | cons s rest =>
    rw [hs] at hrun htr
    dsimp only at hrun htr
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok hrun
    split at h2
    · rename_i hfo1
      cases ht1 : trackPostSteps pc.shrink cap (s :: rest) P g with
      | none => rw [ht1] at htr; cases htr
      | some pg1 =>
        obtain ⟨Pt1, g1⟩ := pg1
        rw [ht1] at htr
        obtain ⟨rfl, hw1, hlt1, har1, hsim1⟩ := trackPostSteps_sound (s :: rest) hw hlt h1 ht1
        simp only [hfo1, ↓reduceIte, h2, Option.some.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, rfl⟩ := htr
        have hEq := Pipeline.Proof.checkGlobalNodes_ok h2
        rw [hEq]
        exact ⟨rfl, hw1, hlt1, har1, hsim1⟩
    · cases h2

theorem trackClosures_sound {decl : List Nat} {P Q Qt : Program} {post : Option Pipeline.PostCert}
    {cap : Nat} {g g' : GlobalId} (hw : P.WF) (hlt : g < P.size)
    (hrun : Pipeline.closures decl P post cap = .ok Q)
    (htr : trackClosures decl P post cap g = some (Qt, g')) :
    Qt = Q ∧ Q.WF ∧ g' < Q.size ∧ Q.arity? g' = P.arity? g ∧
    ∀ xs, (∀ v ∈ xs, isFirstOrderVal v = true) →
      (∀ gd, Q.global? g' = some gd → xs.length = gd.ps.length) →
      Sim (fun v w => anfBoxObs v = anfBoxObs w) id
        (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g' xs) := by
  unfold Pipeline.closures at hrun
  unfold trackClosures at htr
  split at hrun
  · rename_i hpl
    simp only [hpl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
    simp only [Except.ok.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := htr
    subst hrun
    exact ⟨rfl, hw, hlt, rfl, fun _ _ _ => sim_box_refl _⟩
  · rename_i hpl
    split at htr
    · exact absurd ‹_› hpl
    obtain ⟨E, hE', hrest⟩ := Lam.ModesOk.bind_ok hrun
    have hE : Entry.run decl P = .ok E := by
      cases he : Entry.run decl P with
      | error e => rw [he] at hE'; cases hE'
      | ok E' => rw [he] at hE'; cases hE'; rfl
    obtain ⟨Q8, h8, hpost⟩ := Lam.ModesOk.bind_ok hrest
    rw [hE] at htr
    dsimp only at htr
    rw [h8] at htr
    dsimp only at htr
    have hEnt := entry_internal_sim_fo_box hw hE g [] (fun _ h => by cases h)
    have hltE : g < E.size := (hEnt.2.1 hlt).1
    have hw8 : Q8.WF := (Defun.Proof.step_correct hEnt.1 h8).1
    have h8g : g < Q8.size ∧ Q8.arity? g = E.arity? g := by
      obtain ⟨X, hXP, hXQ, hX⟩ := Defun.Proof.run_valid hEnt.1.1 (Defun.Proof.defun_run h8)
      subst hXP hXQ
      obtain ⟨gd, hgd⟩ := hEnt.1.2 g hltE
      obtain ⟨gd', hq, hps, -⟩ := hX.old g gd hgd
      exact ⟨hw8.1 g gd' hq, by simp [Program.arity?, hgd, hq, GDef.arity, hps]⟩
    obtain ⟨rfl, hwQ, hltQ, harPost, hsimPost⟩ := trackRunPost_sound hw8 h8g.1 hpost htr
    have harAll : Qt.arity? g' = P.arity? g := harPost.trans (h8g.2.trans (hEnt.2.1 hlt).2)
    refine ⟨rfl, hwQ, hltQ, harAll, fun xs hfo harQ => ?_⟩
    have harE : ∀ gd, E.global? g = some gd → xs.length = gd.ps.length := by
      intro gd hEg
      have harQE : Qt.arity? g' = E.arity? g := harPost.trans h8g.2
      simp only [Program.arity?, hEg] at harQE
      obtain ⟨gdQ, hQg, hpsEq⟩ := Option.map_eq_some_iff.1 harQE
      exact (harQ gdQ hQg).trans hpsEq
    have hsimE := (entry_internal_sim_fo_box hw hE g xs hfo).2.2
    have hsim8 := (defun_global_sim_fo_box hEnt.1 h8 g xs hfo harE).2.2
    exact sim_box_comp (Anf.run_mono Qt g' xs)
      (sim_box_comp (Anf.run_mono Q8 g xs) hsimE hsim8)
      (hsimPost xs hfo)

end IxCC.Anf

/-! ## Section 4: Part A — Explicit `SimClocked` Across `Src → Lam → Anf → Fir` -/

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Sim SimClocked SimClockedSafe NeverStuck NoResource Obs behaviour)

private theorem forall2_getElem?' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) :
    ∀ {idx : Nat} {a : α}, xs[idx]? = some a → ∃ b, ys[idx]? = some b ∧ R a b := by
  induction h with
  | nil => intro _ _ ha; simp at ha
  | cons hab _ ih =>
    intro idx a ha
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha; exact ⟨_, rfl, hab⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at ha
      exact ih ha

private theorem semForall2_length' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Sem.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `anfOf` root-indexed `Sem.Sim` retaining the exact backward clock (`id` for `xs ≠ []`,
`(· + 1)` for `xs = []`). -/
theorem anfOf_sim_fo_box {c : Cert} {src : Src.Program} {lam : Lam.Program} {A : Anf.Program}
    {cap : Nat} (h : anfOf c src lam cap = .ok A) (idx : Nat) (xs : List Anf.Val)
    (hfo : ∀ v ∈ xs, Anf.isFirstOrderVal v = true)
    (hcov : ExactDeclaredFO src idx xs.length ∨ Anf.Pipeline.run c.mid lam cap = .ok A) :
    Sim (fun v w => Anf.lamBoxObs v = Anf.anfBoxObs w) (if xs.isEmpty then (· + 1) else id)
      (Anf.lamRunAt lam idx (xs.map Anf.lamOfFO)) (Anf.runAt A idx xs) := by
  rcases hcov with hexact | hunch
  · obtain ⟨pre, hpre, hcl⟩ := anfOf_ok h
    obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
    have hLamPre := Anf.Pipeline.Proof.run_sim_fo_box hpre idx xs hfo
    have hdeclIdx : ∀ n, decl[idx]? = some n → xs.length = n := by
      intro n hn
      obtain ⟨addr, root, hr, hd⟩ := declaredCounts_get hdecl hn
      exact hexact addr root hr n hd
    have hPreA := Anf.Pipeline.Proof.closures_sim_fo_box (Anf.Pipeline.Proof.run_wf hpre) hclos
      idx xs hfo hdeclIdx
    exact (hLamPre.comp (Anf.runAt_mono A idx xs) hPreA).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  · exact Anf.Pipeline.Proof.run_sim_fo_box hunch idx xs hfo

/-- **Stage 1 (`Src → Lam`) explicit `SimClocked`** given an explicit forward clock bound `fLam`:
exact backward clock map `id`. -/
theorem lamErase_simClocked_of_bound {p : Src.Program} {ch : Src.Relevance.Checked}
    {L : Lam.Program} {st : Lam.Erase.Stats} (h : Lam.erase p ch = .ok (L, st))
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {gLam : Lam.GlobalId}
    (hsrc : p.roots[idx]? = some (addr, root))
    (hlam : L.roots[idx]? = some gLam)
    {srcArgs : List Src.Value} {lamArgs : List Lam.Val}
    (hargs : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G) srcArgs lamArgs)
    {fLam : Nat → Nat}
    (hLamClk : ∀ k v, Src.run p k root srcArgs = .ok v →
      ∃ v', Lam.run L (fLam k) gLam lamArgs = .ok v') :
    ∃ G, SimClocked (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G)
      fLam id (fun k => Src.run p k root srcArgs) (fun k => Lam.run L k gLam lamArgs) := by
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct h
  have hmapIdx : (p.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam', hlamIdx, hsimLam⟩ := forall2_getElem?' hF2 hmapIdx
  rw [hlam, Option.some.injEq] at hlamIdx
  subst hlamIdx
  exact ⟨G, SimClocked.ofSim_clock (Lam.run_mono L gLam lamArgs)
    (hsimLam srcArgs lamArgs (hargs G)) hLamClk⟩

/-- **Stage 1 (`Src → Lam`) `SimClocked`** extracting the forward clock map cleanly from
`Lam.Erase.Proof.erase_correct` and `lam_run_ne_resource` while keeping exact backward clock `id`. -/
theorem lamErase_simClocked_fwd {p : Src.Program} {ch : Src.Relevance.Checked}
    {L : Lam.Program} {st : Lam.Erase.Stats} (h : Lam.erase p ch = .ok (L, st))
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {gLam : Lam.GlobalId}
    (hsrc : p.roots[idx]? = some (addr, root))
    (hlam : L.roots[idx]? = some gLam)
    {srcArgs : List Src.Value} {lamArgs : List Lam.Val}
    (hargs : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G) srcArgs lamArgs) :
    ∃ (G : Key.GKey → Lam.GlobalId → Prop) (fLam : Nat → Nat),
      SimClocked (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G)
        fLam id (fun k => Src.run p k root srcArgs) (fun k => Lam.run L k gLam lamArgs) := by
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct h
  have hmapIdx : (p.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam', hlamIdx, hsimLam⟩ := forall2_getElem?' hF2 hmapIdx
  rw [hlam, Option.some.injEq] at hlamIdx
  subst hlamIdx
  obtain ⟨fLam, hsc⟩ := SimClocked.exists_of_sim (Lam.run_mono L gLam lamArgs)
    (lam_run_ne_resource L gLam lamArgs) (hsimLam srcArgs lamArgs (hargs G))
  exact ⟨G, fLam, hsc⟩

/-- **Stage 3 (`Anf → Fir`) explicit `SimClocked`** for ANY global `g < A.size` (both exported
and internal!):
- exact forward clock map `fFwd := id` (`k ↦ k`, from `Fir.Proof.run_ok`);
- explicit backward clock map `fBwd := fun k => Fir.tickBound A * (k + 1)` (from `Fir.Proof.run_sim`). -/
theorem anf_to_fir_simClocked {A : Anf.Program} {F : Fir.Program} (hl : Fir.lower A = .ok F)
    {g : Anf.GlobalId} (hs : g < A.size) {gd : Anf.GDef} (hg : A.global? g = some gd)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs A anfArgs firArgs) (hlAr : anfArgs.length = gd.ps.length) :
    SimClocked (Fir.Proof.VR A) id (fun k => Fir.tickBound A * (k + 1))
      (fun k => Anf.run A k g anfArgs) (fun k => Fir.run F k g firArgs) :=
  SimClocked.ofSim (Fir.run_mono F g firArgs)
    (Fir.Proof.run_sim hl hs hg hvs hlAr)
    (fun _ _ hv => Fir.Proof.run_ok hl hs hg hvs hlAr hv)

/-- **Stage 3 (`Anf → Fir`) explicit `SimClocked` for a `FrontFir` artifact** at export `idx`. -/
theorem front_fir_anf_to_fir_clocked_sim {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {g : Fir.FunId} (hexp : f.fir.exports[idx]? = some g)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length) :
    SimClocked (Fir.Proof.VR f.anf) id (fun k => Fir.tickBound f.anf * (k + 1))
      (fun k => Anf.run f.anf k g anfArgs) (fun k => Fir.run f.fir k g firArgs) := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hgLt
  have hlen : anfArgs.length = gd.ps.length := (semForall2_length' hvs).trans (har gd hgd)
  exact anf_to_fir_simClocked hfir hgLt hgd hvs hlen

/-- **Stage 3 (`Anf → Fir`) explicit `SimClocked`** with automatic `har` discharge from
`ExactDeclaredFO`. -/
theorem front_fir_anf_to_fir_clocked_sim_exact {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length) :
    SimClocked (Fir.Proof.VR f.anf) id (fun k => Fir.tickBound f.anf * (k + 1))
      (fun k => Anf.run f.anf k g anfArgs) (fun k => Fir.run f.fir k g firArgs) :=
  front_fir_anf_to_fir_clocked_sim h hexp hvs (front_fir_exactDeclared_arity h hsrc hexp hexact)

/-- Explicit backward clock map across the full front half `Src → Lam → Anf → Fir`:
`Fir.tickBound f.anf * (k + 1)` when arguments are non-empty, `+ 1` for 0-argument CAFs. -/
def frontBwdClock (f : FrontFir) (isEmptyArgs : Bool) (k : Nat) : Nat :=
  if isEmptyArgs then Fir.tickBound f.anf * (k + 1) + 1 else Fir.tickBound f.anf * (k + 1)

/-- **Full 3-stage `SimClocked` composition (`Src → Lam → Anf → Fir`)** from explicit
`Src → Lam` (`fLam`) and `Lam → Anf` (`fAnf`) forward clock bounds, retaining the full
non-lossy `StructuredOutRel f` (including `Fir.Proof.VR`):
- forward clock: `fun k => fAnf (fLam k)` (`Anf → Fir` contributes `id`!);
- backward clock: `frontBwdClock f firArgs.isEmpty` (`Fir.tickBound f.anf * (k + 1) (+ 1)`). -/
theorem front_fir_simClocked_of_anf_bound {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k v, Src.run f.src k root srcArgs = .ok v →
        ∃ v', Lam.run f.lam (fLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, Anf.run f.anf (fAnf k) g anfArgs = .ok vAnf) :
    SimClocked (StructuredOutRel f)
      (fun k => fAnf (fLam k)) (frontBwdClock f firArgs.isEmpty)
      (fun k => Src.run f.src k root srcArgs) (fun k => Fir.run f.fir k g firArgs) := by
  obtain ⟨-, ⟨_, herase⟩, hanfOf, hfir⟩ := runFir_spec h
  have hlen2 : anfArgs.length = firArgs.length := semForall2_length' hanfFir
  have hempty : anfArgs.isEmpty = firArgs.isEmpty := by
    cases anfArgs <;> cases firArgs <;> simp_all
  -- Stage 1: Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmapIdx : (f.src.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam, hlamIdx, hsimLam⟩ := forall2_getElem?' hF2 hmapIdx
  have hsc1 : SimClocked (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      fLam id (fun k => Src.run f.src k root srcArgs)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO)) :=
    SimClocked.ofSim_clock (Lam.run_mono f.lam gLam (anfArgs.map Anf.lamOfFO))
      (hsimLam srcArgs (anfArgs.map Anf.lamOfFO) (hsrcLam G))
      (hLamClk gLam hlamIdx)
  -- Stage 2: Lam → Anf
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hcovAnf : ExactDeclaredFO f.src idx anfArgs.length ∨
      Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf := by
    rw [hlen2]; exact hcov
  have hSimMid0 := anfOf_sim_fo_box hanfOf idx anfArgs hfo hcovAnf
  have hSimMid : Sim (fun v w => Anf.lamBoxObs v = Anf.anfBoxObs w)
      (if firArgs.isEmpty then (· + 1) else id)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO))
      (fun k => Anf.run f.anf k g anfArgs) := by
    rw [← hempty]
    exact hSimMid0.congr (fun k => by simp [Anf.lamRunAt, hlamIdx])
      (fun k => by simp [Anf.runAt, hanfIdx])
  have hsc2 : SimClocked (fun v w => Anf.lamBoxObs v = Anf.anfBoxObs w)
      fAnf (if firArgs.isEmpty then (· + 1) else id)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO))
      (fun k => Anf.run f.anf k g anfArgs) :=
    SimClocked.ofSim_clock (Anf.run_mono f.anf g anfArgs) hSimMid (hAnfClk gLam hlamIdx)
  -- Stage 3: Anf → Fir (exact forward clock id!)
  have hsc3 := front_fir_anf_to_fir_clocked_sim h hexp hanfFir har
  -- Compose all 3 stages via SimClocked.comp!
  have hsc12 := hsc1.comp hsc2
  have hsc123 := hsc12.comp hsc3
  have hBwdEq : (id ∘ (if firArgs.isEmpty then (· + 1) else id)) ∘
      (fun k => Fir.tickBound f.anf * (k + 1)) = frontBwdClock f firArgs.isEmpty := by
    funext k
    unfold frontBwdClock
    cases firArgs.isEmpty <;> rfl
  rw [hBwdEq] at hsc123
  exact hsc123.mono_rel fun vSrc w ⟨vAnf, ⟨vLam, hvrLam, hBox⟩, hvrFir⟩ =>
    ⟨vLam, vAnf, ⟨G, hvrLam⟩, hBox, hvrFir⟩

/-- **Unconditional 3-stage `SimClocked` (`Src → Lam → Anf → Fir`)**: packages the residual
`Src → Lam` and `Lam → Anf` forward clock maps cleanly while keeping `Anf → Fir` forward
clock `id` and the full end-to-end backward clock `frontBwdClock f firArgs.isEmpty` explicit. -/
theorem front_fir_simClocked {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length) :
    ∃ (fLam fAnf : Nat → Nat),
      SimClocked (StructuredOutRel f)
        (fun k => fAnf (fLam k)) (frontBwdClock f firArgs.isEmpty)
        (fun k => Src.run f.src k root srcArgs) (fun k => Fir.run f.fir k g firArgs) := by
  obtain ⟨-, ⟨_, herase⟩, hanfOf, hfir⟩ := runFir_spec h
  obtain ⟨anfArgs, hfo, hsrcLam, hanfFir⟩ := hargs
  have hlen2 : anfArgs.length = firArgs.length := semForall2_length' hanfFir
  have hempty : anfArgs.isEmpty = firArgs.isEmpty := by
    cases anfArgs <;> cases firArgs <;> simp_all
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmapIdx : (f.src.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam, hlamIdx, hsimLam⟩ := forall2_getElem?' hF2 hmapIdx
  obtain ⟨fLam, hsc1⟩ := SimClocked.exists_of_sim
    (Lam.run_mono f.lam gLam (anfArgs.map Anf.lamOfFO))
    (lam_run_ne_resource f.lam gLam (anfArgs.map Anf.lamOfFO))
    (hsimLam srcArgs (anfArgs.map Anf.lamOfFO) (hsrcLam G))
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hcovAnf : ExactDeclaredFO f.src idx anfArgs.length ∨
      Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf := by
    rw [hlen2]; exact hcov
  have hSimMid0 := anfOf_sim_fo_box hanfOf idx anfArgs hfo hcovAnf
  have hSimMid : Sim (fun v w => Anf.lamBoxObs v = Anf.anfBoxObs w)
      (if firArgs.isEmpty then (· + 1) else id)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO))
      (fun k => Anf.run f.anf k g anfArgs) := by
    rw [← hempty]
    exact hSimMid0.congr (fun k => by simp [Anf.lamRunAt, hlamIdx])
      (fun k => by simp [Anf.runAt, hanfIdx])
  have hsc3 := front_fir_anf_to_fir_clocked_sim h hexp hanfFir har
  have hNoAnfRes : NoResource (fun k => Anf.run f.anf k g anfArgs) :=
    NoResource.of_sim hsc3.toSim (fun k fl => fir_run_ne_resource f.fir k g firArgs fl)
  obtain ⟨fAnf, hsc2⟩ := SimClocked.exists_of_sim (Anf.run_mono f.anf g anfArgs) hNoAnfRes hSimMid
  have hsc123 := (hsc1.comp hsc2).comp hsc3
  have hBwdEq : (id ∘ (if firArgs.isEmpty then (· + 1) else id)) ∘
      (fun k => Fir.tickBound f.anf * (k + 1)) = frontBwdClock f firArgs.isEmpty := by
    funext k
    unfold frontBwdClock
    cases firArgs.isEmpty <;> rfl
  rw [hBwdEq] at hsc123
  exact ⟨fLam, fAnf, hsc123.mono_rel fun vSrc w ⟨vAnf, ⟨vLam, hvrLam, hBox⟩, hvrFir⟩ =>
    ⟨vLam, vAnf, ⟨G, hvrLam⟩, hBox, hvrFir⟩⟩

/-- **Explicit-clock structured forward simulation (`Src` → `Fir`)** (general `hcov` and `har`):
given explicit `Src → Lam` (`fLam`) and `Lam → Anf` (`fAnf`) forward clock bounds, derives
`Fir.run f.fir (fAnf (fLam kSrc)) g firArgs = .ok w ∧ Fir.Proof.VR f.anf vAnf w` at the
exact composed clock `fAnf (fLam kSrc)` (since `Anf → Fir` is clock-exact `id`). -/
theorem front_fir_structured_forward_clocked_explicit_of_arity {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k v, Src.run f.src k root srcArgs = .ok v →
        ∃ v', Lam.run f.lam (fLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, Anf.run f.anf (fAnf k) g anfArgs = .ok vAnf)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir (fAnf (fLam kSrc)) g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  have hsc := front_fir_simClocked_of_anf_bound h hsrc hexp hfo hsrcLam hanfFir hcov har
    hLamClk hAnfClk
  obtain ⟨w, hFirOk, hRel⟩ := hsc.fwd kSrc vSrc hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  exact ⟨vAnf, w, hFirOk, hvr, hRel, hRel.obs_eq, (Fir.Proof.lower_fields hfir).2.2.1⟩

/-- **Explicit-clock structured forward simulation (`Src` → `Fir`)** with automatic `har`
discharge from `ExactDeclaredFO`. -/
theorem front_fir_structured_forward_clocked_explicit {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k v, Src.run f.src k root srcArgs = .ok v →
        ∃ v', Lam.run f.lam (fLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, Anf.run f.anf (fAnf k) g anfArgs = .ok vAnf)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir (fAnf (fLam kSrc)) g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors :=
  front_fir_structured_forward_clocked_explicit_of_arity h hsrc hexp hfo hsrcLam hanfFir
    (.inl hexact) (front_fir_exactDeclared_arity h hsrc hexp hexact) hLamClk hAnfClk hSrcRun

/-- **Explicit-clock structured forward simulation** specialized to programs where the
closures step left `Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf` unchanged. -/
theorem front_fir_structured_forward_clocked_explicit_unchanged {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hunch : Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k v, Src.run f.src k root srcArgs = .ok v →
        ∃ v', Lam.run f.lam (fLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, Anf.run f.anf (fAnf k) g anfArgs = .ok vAnf)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir (fAnf (fLam kSrc)) g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors :=
  front_fir_structured_forward_clocked_explicit_of_arity h hsrc hexp hfo hsrcLam hanfFir
    (.inr hunch) har hLamClk hAnfClk hSrcRun

/-- **Explicit-clock structured backward simulation (`Fir` → `Src`)** with ZERO external
clock hypotheses: any terminating `Fir.run` at clock `kFir` yields a terminating or stuck
`Src.run` at the explicit clock `frontBwdClock f firArgs.isEmpty kFir` retaining the full
non-lossy `StructuredOutRel f vSrc w`. -/
theorem front_fir_structured_backward_clocked_explicit {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.run f.fir kFir g firArgs = .ok w) :
    (∃ vSrc, Src.run f.src (frontBwdClock f firArgs.isEmpty kFir) root srcArgs = .ok vSrc ∧
      StructuredOutRel f vSrc w ∧ f.srcObs vSrc = Fir.obsV w) ∨
    Src.run f.src (frontBwdClock f firArgs.isEmpty kFir) root srcArgs = .stuck := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  obtain ⟨fd, hfd, hargLen⟩ := fir_run_ok_arity hrun
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  have har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length := by
    intro gd hgd
    obtain ⟨fd', hfd', hfun⟩ := Fir.Proof.lower_fun hfir hgd hgLt
    rw [hfd, Option.some.injEq] at hfd'
    subst hfd'
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    rw [hargLen, hfp]; simp
  obtain ⟨_, _, hsc⟩ := front_fir_simClocked h hsrc hexp hargs hcov har
  rcases hsc.bwd kFir w hrun with ⟨vSrc, hSrcOk, hRel⟩ | hst
  · exact .inl ⟨vSrc, hSrcOk, hRel, hRel.obs_eq⟩
  · exact .inr hst

/-- **Safe explicit-clock structured backward simulation (`Fir` → `Src`)**: eliminates `.stuck`
given `NeverStuck`. -/
theorem front_fir_structured_backward_clocked_safe {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.run f.fir kFir g firArgs = .ok w)
    (hns : NeverStuck (fun k => Src.run f.src k root srcArgs)) :
    ∃ vSrc, Src.run f.src (frontBwdClock f firArgs.isEmpty kFir) root srcArgs = .ok vSrc ∧
      StructuredOutRel f vSrc w ∧ f.srcObs vSrc = Fir.obsV w := by
  rcases front_fir_structured_backward_clocked_explicit h hsrc hexp hargs hcov hrun with
    ⟨vSrc, hSrcOk, hRel, hObs⟩ | hst
  · exact ⟨vSrc, hSrcOk, hRel, hObs⟩
  · exact False.elim (hns _ hst)

/-! ## Section 5: Part B — Internal-Function Provenance & Forward/Backward Simulation -/

/-- Provenance chain linking a non-exported internal helper constant `c : Src.CId` through
`Lam.GlobalId` `gLam`, `Anf.GlobalId` `gAnf`, and `Fir.FunId` `fid` for a `FrontFir`
artifact `f`, without requiring `c ∈ f.src.roots` or `fid ∈ f.fir.exports`. -/
structure InternalProvenance (f : FrontFir) (c : Src.CId) (gLam : Lam.GlobalId)
    (gAnf : Anf.GlobalId) (fid : Fir.FunId) : Prop where
  /-- `gLam` lies within `f.lam`'s global table. -/
  lamInBounds : gLam < f.lam.size
  /-- `gLam` takes only strict parameters (so `Anf.convert` simulates value-argument calls). -/
  lamStrict : Anf.Convert.rootStrict f.lam gLam = true
  /-- `gLam` in `f.lam` is the erased global for `c` (δ-body `.const` or special-head `.wrapper`). -/
  srcToLam : ∃ gl, f.lam.global? gLam = some gl ∧
    (((Lam.Erase.Input.ofProgram f.src f.checked).deltaBody c).isSome = true ∧
      gl.key = .const c (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram f.src f.checked) c) ∨
     ∃ hd, (Lam.Erase.Input.ofProgram f.src f.checked).headOf c = some hd ∧
      gl.key = .wrapper hd (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram f.src f.checked) c))
  /-- `gLam` in `f.lam` maps to `gAnf` in `f.anf` preserving first-order `BoxObs`
  semantics on all exact-arity first-order inputs. -/
  lamToAnf : ∀ (xs : List Anf.Val),
    (∀ v ∈ xs, Anf.isFirstOrderVal v = true) →
    (∀ gd, f.anf.global? gAnf = some gd → xs.length = gd.ps.length) →
    Sim (fun vLam vAnf => Anf.lamBoxObs vLam = Anf.anfBoxObs vAnf)
      (if xs.isEmpty then (· + 1) else id)
      (fun k => Lam.run f.lam k gLam (xs.map Anf.lamOfFO))
      (fun k => Anf.run f.anf k gAnf xs)
  /-- `gAnf` lies within `f.anf`'s global table. -/
  anfInBounds : gAnf < f.anf.size
  /-- `Fir.lower` maps `Anf.GlobalId` to `Fir.FunId` identically (`fid = gAnf`). -/
  anfToFir : fid = gAnf
  /-- `fid` exists in `f.fir`. -/
  firFunExists : (f.fir.fun? fid).isSome = true

/-- Computable tracker following `gLam` through `Recheck.anfOf` (`Anf.Pipeline.run` +
`closuresOf`). -/
def trackAnfOf (cfg : Config) (cert : Cert) (src : Src.Program) (lam : Lam.Program)
    (gLam : Lam.GlobalId) : Option (Anf.Program × Anf.GlobalId) :=
  match Anf.Pipeline.checkLamNodes lam >>= Anf.convert >>=
      fun Q => Anf.Pipeline.checkGlobalNodes Q cfg.maxBackWork with
  | .error _ => none
  | .ok P0 =>
    match Anf.trackAnfSteps cert.mid.shrink cfg.maxBackWork cert.mid.steps P0 gLam with
    | none => none
    | some (pre, gPre) =>
      match declaredCounts src with
      | none => none
      | some decl => Anf.trackClosures decl pre cert.mid.post cfg.maxBackWork gPre

/-- Computable, kernel-evaluable provenance checker for `Src.CId → Lam.GlobalId → Anf.GlobalId → Fir.FunId`. -/
def checkInternalProvenance (cfg : Config) (cert : Cert) (f : FrontFir)
    (c : Src.CId) (gLam : Lam.GlobalId) (gAnf : Anf.GlobalId) (fid : Fir.FunId) : Bool :=
  let I := Lam.Erase.Input.ofProgram f.src f.checked
  let q := Lam.Erase.Proof.rootProf I c
  let srcToLamOk : Bool :=
    match f.lam.global? gLam with
    | some gl =>
      ((I.deltaBody c).isSome && gl.key == .const c q) ||
      (match I.headOf c with
       | some hd => gl.key == .wrapper hd q
       | none => false)
    | none => false
  let anfTrackOk : Bool :=
    match trackAnfOf cfg cert f.src f.lam gLam with
    | some (_, gTracked) => gTracked == gAnf
    | none => false
  decide (gLam < f.lam.size) &&
  Anf.Convert.rootStrict f.lam gLam &&
  srcToLamOk &&
  anfTrackOk &&
  decide (gAnf < f.anf.size) &&
  (fid == gAnf) &&
  (f.fir.fun? fid).isSome

/-- Soundness of the decidable checker `checkInternalProvenance`: whenever `runFir cfg P cert = .ok f`
and `checkInternalProvenance cfg cert f c gLam gAnf fid = true`, full `InternalProvenance` holds. -/
theorem internalProvenance_of_check {cfg : Config} {P : Src.Program} {cert : Cert} {f : FrontFir}
    (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hchk : checkInternalProvenance cfg cert f c gLam gAnf fid = true) :
    InternalProvenance f c gLam gAnf fid := by
  unfold checkInternalProvenance at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hLamLt, hStrict⟩, hSrcLamB⟩, hTrackB⟩, hAnfLt⟩, hFidEq⟩, hFirSome⟩ := hchk
  -- 1. Extract srcToLam witness
  have hSrcToLam : ∃ gl, f.lam.global? gLam = some gl ∧
      (((Lam.Erase.Input.ofProgram f.src f.checked).deltaBody c).isSome = true ∧
        gl.key = .const c (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram f.src f.checked) c) ∨
       ∃ hd, (Lam.Erase.Input.ofProgram f.src f.checked).headOf c = some hd ∧
        gl.key = .wrapper hd (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram f.src f.checked) c)) := by
    cases hgl : f.lam.global? gLam with
    | none => simp [hgl] at hSrcLamB
    | some gl =>
      rw [hgl] at hSrcLamB
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hSrcLamB
      refine ⟨gl, rfl, ?_⟩
      rcases hSrcLamB with ⟨hdb, hkeq⟩ | hwrap
      · exact .inl ⟨hdb, hkeq⟩
      · cases hhd : (Lam.Erase.Input.ofProgram f.src f.checked).headOf c with
        | none => rw [hhd] at hwrap; cases hwrap
        | some hd =>
          rw [hhd] at hwrap
          simp only [beq_iff_eq] at hwrap
          exact .inr ⟨hd, rfl, hwrap⟩
  -- 2. Replay anfOf alongside trackAnfOf
  obtain ⟨-, -, hanfOf, -⟩ := runFir_spec h
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok hanfOf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  unfold Anf.Pipeline.run at hpre
  obtain ⟨P1, hP1, hsteps⟩ := Lam.ModesOk.bind_ok hpre
  obtain ⟨P0, hconv0, hc0⟩ := Lam.ModesOk.bind_ok hP1
  obtain ⟨L', hl', hconv⟩ := Lam.ModesOk.bind_ok hconv0
  have hL' : f.lam = L' := Anf.Pipeline.Proof.checkLamNodes_ok hl'
  rw [← hL'] at hconv
  have hP1Eq : P1 = P0 := Anf.Pipeline.Proof.checkGlobalNodes_ok hc0
  rw [hP1Eq] at hsteps
  have hTrackEq : trackAnfOf cfg cert f.src f.lam gLam =
      match Anf.trackAnfSteps cert.mid.shrink cfg.maxBackWork cert.mid.steps P0 gLam with
      | none => none
      | some (pre', gPre) => Anf.trackClosures decl pre' cert.mid.post cfg.maxBackWork gPre := by
    unfold trackAnfOf
    have hinit : (Anf.Pipeline.checkLamNodes f.lam >>= Anf.convert >>=
        fun Q => Anf.Pipeline.checkGlobalNodes Q cfg.maxBackWork) = .ok P0 := by
      rw [← hP1Eq]
      exact hP1
    rw [hinit]
    dsimp only
    cases Anf.trackAnfSteps cert.mid.shrink cfg.maxBackWork cert.mid.steps P0 gLam with
    | none => rfl
    | some pg => rw [hdecl]
  rw [hTrackEq] at hTrackB
  cases htSteps : Anf.trackAnfSteps cert.mid.shrink cfg.maxBackWork cert.mid.steps P0 gLam with
  | none => rw [htSteps] at hTrackB; cases hTrackB
  | some pPre =>
    obtain ⟨preT, gPre⟩ := pPre
    rw [htSteps] at hTrackB
    dsimp only at hTrackB
    have hwf0 := Anf.Pipeline.Proof.convert_wf hconv
    have hsz0 : P0.size = f.lam.size := (Anf.Convert.Proof.convert_spec hconv).2.1
    obtain ⟨rfl, hwPre, hltPre, _, hsimSteps⟩ :=
      Anf.trackAnfSteps_sound cert.mid.steps hwf0 (by rw [hsz0]; exact hLamLt) hsteps htSteps
    cases htClos : Anf.trackClosures decl preT cert.mid.post cfg.maxBackWork gPre with
    | none => rw [htClos] at hTrackB; cases hTrackB
    | some pAnf =>
      obtain ⟨anfT, gTracked⟩ := pAnf
      rw [htClos] at hTrackB
      simp only [beq_iff_eq] at hTrackB
      subst hTrackB
      obtain ⟨rfl, _, _, _, hsimClos⟩ :=
        Anf.trackClosures_sound hwPre hltPre hclos htClos
      refine ⟨hLamLt, hStrict, hSrcToLam, ?_, hAnfLt, hFidEq, hFirSome⟩
      intro xs hfo har
      have hsimConv := Anf.convert_internal_sim_fo_box hconv hLamLt hStrict xs hfo
      have hsim1 := hsimSteps xs hfo
      have hsim2 := hsimClos xs hfo har
      have hsim12 := (hsimConv.comp (Anf.run_mono preT gPre xs) hsim1).mono
        fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      exact (hsim12.comp (Anf.run_mono f.anf gTracked xs) hsim2).mono
        fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- Lightweight `InternalProvenance` constructor when `Anf.convert f.lam = .ok f.anf`
directly (no middle-end optimization steps or closures rewrite, so `gAnf = gLam = fid`). -/
theorem internalProvenance_of_convert {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    (hconv : Anf.convert f.lam = .ok f.anf)
    {c : Src.CId} {gLam : Lam.GlobalId} {gl : Lam.Global}
    (hLamLt : gLam < f.lam.size)
    (hStrict : Anf.Convert.rootStrict f.lam gLam = true)
    (hgl : f.lam.global? gLam = some gl)
    (hkey : ((Lam.Erase.Input.ofProgram f.src f.checked).deltaBody c).isSome = true ∧
        gl.key = .const c (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram f.src f.checked) c) ∨
      ∃ hd, (Lam.Erase.Input.ofProgram f.src f.checked).headOf c = some hd ∧
        gl.key = .wrapper hd (Lam.Erase.Proof.rootProf (Lam.Erase.Input.ofProgram f.src f.checked) c)) :
    InternalProvenance f c gLam gLam gLam := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  have hsz : f.anf.size = f.lam.size := (Anf.Convert.Proof.convert_spec hconv).2.1
  have hAnfLt : gLam < f.anf.size := by rw [hsz]; exact hLamLt
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hAnfLt
  obtain ⟨fd, hfd, -⟩ := Fir.Proof.lower_fun hfir hgd hAnfLt
  exact ⟨hLamLt, hStrict, ⟨gl, hgl, hkey⟩,
    fun xs hfo _ => Anf.convert_internal_sim_fo_box hconv hLamLt hStrict xs hfo,
    hAnfLt, rfl, by simp [hfd]⟩

/-- **Internal `Anf → Fir` exact-clock `SimClocked`** (`fFwd = id`, `fBwd = tickBound * (k + 1)`),
targeting `Fir.evalCall` directly without requiring `fid ∈ f.fir.exports`. -/
theorem fir_internal_simClocked {cfg : Config} {P : Src.Program} {cert : Cert} {f : FrontFir}
    (h : runFir cfg P cert = .ok f)
    {gAnf : Anf.GlobalId} {fid : Fir.FunId} (hLt : gAnf < f.anf.size) (hEq : fid = gAnf)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length) :
    SimClocked (Fir.Proof.VR f.anf) id (fun k => Fir.tickBound f.anf * (k + 1))
      (fun k => Anf.run f.anf k gAnf anfArgs)
      (fun k => Fir.evalCall f.fir k fid firArgs) := by
  subst hEq
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hLt
  have hlen : anfArgs.length = gd.ps.length := (semForall2_length' hvs).trans (har gd hgd)
  exact anf_to_fir_simClocked hfir hLt hgd hvs hlen

/-- **Internal `Anf → Fir` exact-clock forward simulation (`kFir = kAnf`)** into `Fir.evalCall`,
without requiring `fid ∈ f.fir.exports`! -/
theorem fir_internal_forward_clocked {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {gAnf : Anf.GlobalId} {fid : Fir.FunId} (hLt : gAnf < f.anf.size) (hEq : fid = gAnf)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {kAnf : Nat} {vAnf : Anf.Val}
    (hAnf : Anf.run f.anf kAnf gAnf anfArgs = .ok vAnf) :
    ∃ w, Fir.evalCall f.fir kAnf fid firArgs = .ok w ∧ Fir.Proof.VR f.anf vAnf w :=
  (fir_internal_simClocked h hLt hEq hvs har).fwd kAnf vAnf hAnf

/-- **Internal 3-stage `SimClocked` (`Src → Lam → Anf → Fir`)** from explicit `Src → Lam`
and `Lam → Anf` forward clock bounds, for ANY internal helper with `InternalProvenance`. -/
theorem front_fir_internal_simClocked_of_anf_bound {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ k v, Src.run f.src k c srcArgs = .ok v →
      ∃ v', Lam.run f.lam (fLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
      ∃ vAnf, Anf.run f.anf (fAnf k) gAnf anfArgs = .ok vAnf) :
    SimClocked (StructuredOutRel f)
      (fun k => fAnf (fLam k)) (frontBwdClock f firArgs.isEmpty)
      (fun k => Src.run f.src k c srcArgs)
      (fun k => Fir.evalCall f.fir k fid firArgs) := by
  obtain ⟨-, ⟨_, herase⟩, -, -⟩ := runFir_spec h
  have hlen2 : anfArgs.length = firArgs.length := semForall2_length' hanfFir
  have hempty : anfArgs.isEmpty = firArgs.isEmpty := by
    cases anfArgs <;> cases firArgs <;> simp_all
  -- Stage 1: Src → Lam (internal!)
  obtain ⟨G, hEraseInt⟩ := lam_erase_internal_sim herase
  obtain ⟨gl, hgl, hkey⟩ := hprov.srcToLam
  have hsc1 : SimClocked (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      fLam id (fun k => Src.run f.src k c srcArgs)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO)) :=
    SimClocked.ofSim_clock (Lam.run_mono f.lam gLam (anfArgs.map Anf.lamOfFO))
      (hEraseInt hgl hkey (hsrcLam G)) hLamClk
  -- Stage 2: Lam → Anf (internal!)
  have harAnf : ∀ gd, f.anf.global? gAnf = some gd → anfArgs.length = gd.ps.length :=
    fun gd hgd => hlen2.trans (har gd hgd)
  have hSimMid0 := hprov.lamToAnf anfArgs hfo harAnf
  have hSimMid : Sim (fun v w => Anf.lamBoxObs v = Anf.anfBoxObs w)
      (if firArgs.isEmpty then (· + 1) else id)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO))
      (fun k => Anf.run f.anf k gAnf anfArgs) := by
    rw [← hempty]; exact hSimMid0
  have hsc2 := SimClocked.ofSim_clock (Anf.run_mono f.anf gAnf anfArgs) hSimMid hAnfClk
  -- Stage 3: Anf → Fir (internal, exact forward clock id!)
  have hsc3 := fir_internal_simClocked h hprov.anfInBounds hprov.anfToFir hanfFir har
  -- Compose all 3 stages
  have hsc123 := (hsc1.comp hsc2).comp hsc3
  have hBwdEq : (id ∘ (if firArgs.isEmpty then (· + 1) else id)) ∘
      (fun k => Fir.tickBound f.anf * (k + 1)) = frontBwdClock f firArgs.isEmpty := by
    funext k
    unfold frontBwdClock
    cases firArgs.isEmpty <;> rfl
  rw [hBwdEq] at hsc123
  exact hsc123.mono_rel fun vSrc w ⟨vAnf, ⟨vLam, hvrLam, hBox⟩, hvrFir⟩ =>
    ⟨vLam, vAnf, ⟨G, hvrLam⟩, hBox, hvrFir⟩

/-- **Unconditional internal 3-stage `SimClocked` (`Src → Lam → Anf → Fir`)** for ANY
non-exported internal helper with `InternalProvenance`. -/
theorem front_fir_internal_simClocked {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length) :
    ∃ (fLam fAnf : Nat → Nat),
      SimClocked (StructuredOutRel f)
        (fun k => fAnf (fLam k)) (frontBwdClock f firArgs.isEmpty)
        (fun k => Src.run f.src k c srcArgs)
        (fun k => Fir.evalCall f.fir k fid firArgs) := by
  obtain ⟨-, ⟨_, herase⟩, -, -⟩ := runFir_spec h
  obtain ⟨anfArgs, hfo, hsrcLam, hanfFir⟩ := hargs
  have hlen2 : anfArgs.length = firArgs.length := semForall2_length' hanfFir
  have hempty : anfArgs.isEmpty = firArgs.isEmpty := by
    cases anfArgs <;> cases firArgs <;> simp_all
  obtain ⟨G, hEraseInt⟩ := lam_erase_internal_sim herase
  obtain ⟨gl, hgl, hkey⟩ := hprov.srcToLam
  obtain ⟨fLam, hsc1⟩ := SimClocked.exists_of_sim
    (Lam.run_mono f.lam gLam (anfArgs.map Anf.lamOfFO))
    (lam_run_ne_resource f.lam gLam (anfArgs.map Anf.lamOfFO))
    (hEraseInt hgl hkey (hsrcLam G))
  have harAnf : ∀ gd, f.anf.global? gAnf = some gd → anfArgs.length = gd.ps.length :=
    fun gd hgd => hlen2.trans (har gd hgd)
  have hSimMid0 := hprov.lamToAnf anfArgs hfo harAnf
  have hSimMid : Sim (fun v w => Anf.lamBoxObs v = Anf.anfBoxObs w)
      (if firArgs.isEmpty then (· + 1) else id)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO))
      (fun k => Anf.run f.anf k gAnf anfArgs) := by
    rw [← hempty]; exact hSimMid0
  have hsc3 := fir_internal_simClocked h hprov.anfInBounds hprov.anfToFir hanfFir har
  have hNoAnfRes : NoResource (fun k => Anf.run f.anf k gAnf anfArgs) :=
    NoResource.of_sim hsc3.toSim (fun k fl => fir_run_ne_resource f.fir k fid firArgs fl)
  obtain ⟨fAnf, hsc2⟩ := SimClocked.exists_of_sim (Anf.run_mono f.anf gAnf anfArgs) hNoAnfRes hSimMid
  have hsc123 := (hsc1.comp hsc2).comp hsc3
  have hBwdEq : (id ∘ (if firArgs.isEmpty then (· + 1) else id)) ∘
      (fun k => Fir.tickBound f.anf * (k + 1)) = frontBwdClock f firArgs.isEmpty := by
    funext k
    unfold frontBwdClock
    cases firArgs.isEmpty <;> rfl
  rw [hBwdEq] at hsc123
  exact ⟨fLam, fAnf, hsc123.mono_rel fun vSrc w ⟨vAnf, ⟨vLam, hvrLam, hBox⟩, hvrFir⟩ =>
    ⟨vLam, vAnf, ⟨G, hvrLam⟩, hBox, hvrFir⟩⟩

/-- **Internal-function forward simulation (`Src` → `Fir`)**: lifts any terminating internal
`Src.run f.src kSrc c srcArgs = .ok vSrc` to a terminating `Fir.evalCall f.fir kFir fid firArgs = .ok w`
retaining `StructuredOutRel f vSrc w` and `f.srcObs vSrc = Fir.obsV w`, WITHOUT requiring
`c ∈ f.src.roots` or `fid ∈ f.fir.exports`. -/
theorem front_fir_internal_forward {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc) :
    ∃ kFir w, Fir.evalCall f.fir kFir fid firArgs = .ok w ∧
      StructuredOutRel f vSrc w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨fLam, fAnf, hsc⟩ := front_fir_internal_simClocked h hprov hargs har
  obtain ⟨w, hFirOk, hRel⟩ := hsc.fwd kSrc vSrc hSrcRun
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  exact ⟨fAnf (fLam kSrc), w, hFirOk, hRel, hRel.obs_eq, (Fir.Proof.lower_fields hfir).2.2.1⟩

/-- **`VR`-retaining internal-function forward simulation (`Src` → `Fir`)**: lifts internal
`Src.run` to `Fir.evalCall` retaining `Fir.Proof.VR f.anf vAnf w`, `StructuredOutRel f vSrc w`,
`f.srcObs vSrc = Fir.obsV w`, and `f.fir.ctors = f.anf.ctors`, WITHOUT exporting `fid`. -/
theorem front_fir_internal_forward_vr {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc) :
    ∃ kFir vAnf w, Fir.evalCall f.fir kFir fid firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kFir, w, hFirOk, hRel, hObs, hCtors⟩ :=
    front_fir_internal_forward h hprov hargs har hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  exact ⟨kFir, vAnf, w, hFirOk, hvr, hRel, hObs, hCtors⟩

/-- **Clock-bounded `VR`-retaining internal-function forward simulation (`Src` → `Fir`)**:
upgrades `front_fir_internal_forward_vr` with any clock-bound witness `hClock` via `Fir.run_mono`. -/
theorem front_fir_internal_forward_vr_clocked {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc)
    {bound : Nat} (hClock : ∃ kB wB, kB ≤ bound ∧ Fir.evalCall f.fir kB fid firArgs = .ok wB) :
    ∃ kFir vAnf w, kFir ≤ bound ∧ Fir.evalCall f.fir kFir fid firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kUnb, vAnf, w, hRunUnb, hvr, hRel, hObs, hCtors⟩ :=
    front_fir_internal_forward_vr h hprov hargs har hSrcRun
  obtain ⟨kB, wB, hkB, hRunB⟩ := hClock
  have hwEq : wB = w := by
    have heq := (Fir.run_mono f.fir fid firArgs).eq_of_ne_timeout (k := kB) (k' := kUnb)
      (by rw [Fir.run, hRunB]; simp) (by rw [Fir.run, hRunUnb]; simp)
    rw [Fir.run, Fir.run, hRunB, hRunUnb] at heq
    exact Result.ok.inj heq
  subst hwEq
  exact ⟨kB, vAnf, wB, hkB, hRunB, hvr, hRel, hObs, hCtors⟩

/-- **Explicit-clock internal-function forward simulation (`Src` → `Fir`)**:
derives `Fir.evalCall f.fir (fAnf (fLam kSrc)) fid firArgs = .ok w ∧ Fir.Proof.VR f.anf vAnf w`
at the exact composed clock `fAnf (fLam kSrc)` for any internal helper with `InternalProvenance`. -/
theorem front_fir_internal_forward_clocked_explicit {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ k v, Src.run f.src k c srcArgs = .ok v →
      ∃ v', Lam.run f.lam (fLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
      ∃ vAnf, Anf.run f.anf (fAnf k) gAnf anfArgs = .ok vAnf)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.evalCall f.fir (fAnf (fLam kSrc)) fid firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  have hsc := front_fir_internal_simClocked_of_anf_bound h hprov hfo hsrcLam hanfFir har
    hLamClk hAnfClk
  obtain ⟨w, hFirOk, hRel⟩ := hsc.fwd kSrc vSrc hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  exact ⟨vAnf, w, hFirOk, hvr, hRel, hRel.obs_eq, (Fir.Proof.lower_fields hfir).2.2.1⟩

/-- Direct `Fir.evalCall ... = .ok v` internal forward bridge pinning exact `Fir.Val` `v`
via `Fir.Proof.vr_obsV_injective`. -/
theorem front_fir_internal_forward_vr_eq {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc)
    {v : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 v)
    (hoSrc : f.srcObs vSrc = some o) (hoV : Fir.obsV v = some o) :
    ∃ kFir, Fir.evalCall f.fir kFir fid firArgs = .ok v := by
  obtain ⟨kFir, _, w, hFirOk, hvrW, _, hObsEq, -⟩ :=
    front_fir_internal_forward_vr h hprov hargs har hSrcRun
  obtain ⟨vAnf0, hvrV⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = v := Fir.Proof.vr_obsV_injective hvrW hvrV hoW hoV
  exact ⟨kFir, hwEq ▸ hFirOk⟩

/-- Non-lossy direct `Fir.evalCall ... = .ok v` internal forward bridge via `BoxObs`
(works even when `v` contains kept `.erased` fields). -/
theorem front_fir_internal_forward_box_eq {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc)
    {v : Fir.Val} {b : Anf.BoxObs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 v)
    (hbSrc : f.srcBoxObs vSrc = some b) (hbV : Anf.firBoxObs v = some b) :
    ∃ kFir, Fir.evalCall f.fir kFir fid firArgs = .ok v := by
  obtain ⟨kFir, _, w, hFirOk, hvrW, hRel, _, -⟩ :=
    front_fir_internal_forward_vr h hprov hargs har hSrcRun
  obtain ⟨vAnf0, hvrV⟩ := hv
  have hbW : Anf.firBoxObs w = some b := hRel.boxObs_eq.symm.trans hbSrc
  have hwEq : w = v := vr_boxObs_injective hvrW hvrV hbW hbV
  exact ⟨kFir, hwEq ▸ hFirOk⟩

/-- **Explicit-clock internal backward simulation (`Fir` → `Src`)**: any terminating
internal `Fir.evalCall` at clock `kFir` comes from a terminating or stuck `Src.run` at the
explicit clock `frontBwdClock f firArgs.isEmpty kFir` (with arity discharged automatically). -/
theorem front_fir_internal_backward_clocked {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.evalCall f.fir kFir fid firArgs = .ok w) :
    (∃ vSrc, Src.run f.src (frontBwdClock f firArgs.isEmpty kFir) c srcArgs = .ok vSrc ∧
      StructuredOutRel f vSrc w ∧ f.srcObs vSrc = Fir.obsV w) ∨
    Src.run f.src (frontBwdClock f firArgs.isEmpty kFir) c srcArgs = .stuck := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  obtain ⟨fd, hfd, hargLen⟩ := fir_run_ok_arity (F := f.fir) (k := kFir) (g := fid) (args := firArgs) hrun
  have har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length := by
    intro gd hgd
    obtain ⟨fd', hfd', hfun⟩ := Fir.Proof.lower_fun hfir hgd hprov.anfInBounds
    rw [← hprov.anfToFir, hfd, Option.some.injEq] at hfd'
    subst hfd'
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    rw [hargLen, hfp]; simp
  obtain ⟨_, _, hsc⟩ := front_fir_internal_simClocked h hprov hargs har
  rcases hsc.bwd kFir w hrun with ⟨vSrc, hSrcOk, hRel⟩ | hst
  · exact .inl ⟨vSrc, hSrcOk, hRel, hRel.obs_eq⟩
  · exact .inr hst

/-- **Safe explicit-clock internal backward simulation (`Fir` → `Src`)**. -/
theorem front_fir_internal_backward_clocked_safe {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.evalCall f.fir kFir fid firArgs = .ok w)
    (hns : NeverStuck (fun k => Src.run f.src k c srcArgs)) :
    ∃ vSrc, Src.run f.src (frontBwdClock f firArgs.isEmpty kFir) c srcArgs = .ok vSrc ∧
      StructuredOutRel f vSrc w ∧ f.srcObs vSrc = Fir.obsV w := by
  rcases front_fir_internal_backward_clocked h hprov hargs hrun with
    ⟨vSrc, hSrcOk, hRel, hObs⟩ | hst
  · exact ⟨vSrc, hSrcOk, hRel, hObs⟩
  · exact False.elim (hns _ hst)

/-! ## Section 6: Axiom Fences -/

/--
info: 'IxCC.Sem.SimClocked.comp' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Sem.SimClocked.comp

/--
info: 'IxCC.Sem.SimClocked.toRefines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Sem.SimClocked.toRefines

/--
info: 'IxCC.Recheck.lamErase_simClocked_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamErase_simClocked_fwd

/--
info: 'IxCC.Recheck.anf_to_fir_simClocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anf_to_fir_simClocked

/--
info: 'IxCC.Recheck.front_fir_anf_to_fir_clocked_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_anf_to_fir_clocked_sim

/--
info: 'IxCC.Recheck.front_fir_simClocked_of_anf_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_simClocked_of_anf_bound

/--
info: 'IxCC.Recheck.front_fir_structured_forward_clocked_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward_clocked_explicit

/--
info: 'IxCC.Recheck.front_fir_structured_backward_clocked_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_backward_clocked_explicit

/--
info: 'IxCC.Recheck.internalProvenance_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms internalProvenance_of_check

/--
info: 'IxCC.Recheck.fir_internal_forward_clocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fir_internal_forward_clocked

/--
info: 'IxCC.Recheck.front_fir_internal_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward

/--
info: 'IxCC.Recheck.front_fir_internal_forward_vr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_vr

/--
info: 'IxCC.Recheck.front_fir_internal_forward_vr_clocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_vr_clocked

/--
info: 'IxCC.Recheck.front_fir_internal_forward_clocked_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_clocked_explicit

/--
info: 'IxCC.Recheck.front_fir_internal_backward_clocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_backward_clocked

end IxCC.Recheck
