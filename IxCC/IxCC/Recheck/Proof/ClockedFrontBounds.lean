import IxCC.Recheck.Proof.ClockedFront

/-! # Explicit Fir Clock-Bound Extraction & Preservation (`P1-1`)

Closes the upstream clock-bound extraction gap for certified front-half runs
(`Recheck.runFir` across `Src → Lam → Anf → Fir`), providing two complementary,
zero-cheat mechanisms that emit concrete `(bindSlope, bindSlack)` bounds in the
exact `∃ kFir, kFir ≤ (bindSlope + 1) * (d' + 1) + bindSlack ∧ Fir.run f.fir kFir g firArgs = .ok firOut`
shape required by downstream backend bridges (`CertifiedBindings23` / `BigBoundSoundRelativeBelow`):

1. **Affine/Linear Clock Algebra & Pass-Level Forward Clock Bounds:**
   - Closed-form composition of affine compiler-pass overheads `a * k + b` with
     linear depth bounds `(linSlope + 1) * (d' + 1) + linSlack` (`affine_comp_linear`),
     lifting `ClockedFront.front_fir_structured_forward_clocked_explicit` and
     `front_fir_internal_forward_clocked_explicit` to concrete `(bindSlope, bindSlack)`.
   - Unconditional exact forward-clock `SimClocked` proofs for `Anf.Entry` (internal
     `id`, root `(· + 1)`), `Anf.Prune` (exact `id`), `Anf.Pipeline.closures` (plain `id`),
     and `Fir.lower` (exact `id`).

2. **Unconditional Fir-Level Clock Compression (ZERO `hLamClk` / `hAnfClk` hypotheses!):**
   Combines `front_fir_structured_forward_rel` / `front_fir_internal_forward_vr`
   (which unconditionally produce a terminating `Fir.run f.fir kAny g firArgs = .ok w`
   matching `Src.run`) with kernel-checkable Fir clock-compression theorems:
   - **Decidable DAG Call-Depth Checker (`checkDepthTable`):** certifies any acyclic
     call-graph depth `D` (including `D = 1` for 1-step `ixvm.prim.*` ops and `D = 1..4`
     for non-recursive BLAKE3 helpers `mix4`, `roundNat`, `compressNat`, `parentCV`,
     `digestWordsToByteList`), compressing any `Fir.run P kAny g args = .ok w` directly
     to `Fir.run P D g args = .ok w`.
   - **Decidable Structural-Recursion Checker (`checkStructRecFun`):** tracks a
     unified `valMeasure` (exact `ByteList`/`List` spine length and exact `Nat` value,
     strictly decreasing by 1 under `Fir.projVal`) plus certified DAG helpers of depth
     `≤ H`, compressing any `Fir.run P kAny g args = .ok w` directly to
     `Fir.run P (valMeasure ... + H + 1) g args = .ok w` (giving exact `(0, 0)` for
     `str_byte_size`/`bytes_eq` and `(63, H + 1)` for `bytes.length ≤ 64 * (d' + 1)`!).
   - **General Semantic Budget Compression (`FirCallBudget`):** handles arbitrary
     multi-level nested recursion (such as full `Blake3Linear`:
     `hashByteLoop → mergeLoop / finishFinalBlock → compressNat`), compressing any
     `Fir.run P kAny g args = .ok w` to `Fir.run P (B g args) g args = .ok w`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

/-! ## Section 1: Affine & Linear Clock-Bound Algebra -/

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Sim SimClocked SimClockedSafe NeverStuck NoResource Obs)

/-- Downstream linear clock bound shape matching `CertifiedBindings23`:
`(slope + 1) * (d' + 1) + slack`. -/
def linearClock (slope slack d' : Nat) : Nat :=
  (slope + 1) * (d' + 1) + slack

/-- Affine forward-clock overhead map `k ↦ a * k + b`. -/
def affineClock (a b k : Nat) : Nat :=
  a * k + b

/-- Closed-form slope when composing affine overhead `(a, b)` (with `a ≥ 1`)
after a linear source bound `(linSlope, linSlack)`. -/
def compBindSlope (a linSlope : Nat) : Nat :=
  a * (linSlope + 1) - 1

/-- Closed-form slack when composing affine overhead `(a, b)` after a linear
source bound `(linSlope, linSlack)`. -/
def compBindSlack (a b linSlack : Nat) : Nat :=
  a * linSlack + b

theorem linearClock_mono {s₁ c₁ s₂ c₂ d' : Nat} (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) :
    linearClock s₁ c₁ d' ≤ linearClock s₂ c₂ d' := by
  unfold linearClock
  exact Nat.add_le_add (Nat.mul_le_mul_right (d' + 1) (Nat.add_le_add_right hs 1)) hc

theorem affineClock_mono {a b k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    affineClock a b k₁ ≤ affineClock a b k₂ := by
  unfold affineClock
  exact Nat.add_le_add_right (Nat.mul_le_mul_left a hk) b

theorem affineClock_comp (a₂ b₂ a₁ b₁ k : Nat) :
    affineClock a₂ b₂ (affineClock a₁ b₁ k) = affineClock (a₂ * a₁) (a₂ * b₁ + b₂) k := by
  unfold affineClock
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

theorem affine_comp_linear {a b linSlope linSlack d' kSrc : Nat} (ha : 1 ≤ a)
    (hk : kSrc ≤ linearClock linSlope linSlack d') :
    affineClock a b kSrc ≤ linearClock (compBindSlope a linSlope) (compBindSlack a b linSlack) d' := by
  have h1 : affineClock a b kSrc ≤ affineClock a b (linearClock linSlope linSlack d') :=
    affineClock_mono hk
  have hpos : 1 ≤ a * (linSlope + 1) := Nat.mul_pos ha (Nat.succ_pos _)
  have h2 : affineClock a b (linearClock linSlope linSlack d') =
      linearClock (compBindSlope a linSlope) (compBindSlack a b linSlack) d' := by
    unfold affineClock linearClock compBindSlope compBindSlack
    rw [Nat.sub_add_cancel hpos, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  omega

theorem two_stage_affine_comp_linear {aLam bLam aAnf bAnf linSlope linSlack d' kSrc : Nat}
    (hLam : 1 ≤ aLam) (hAnf : 1 ≤ aAnf)
    (hk : kSrc ≤ linearClock linSlope linSlack d') :
    affineClock aAnf bAnf (affineClock aLam bLam kSrc) ≤
      linearClock (compBindSlope (aAnf * aLam) linSlope)
        (compBindSlack (aAnf * aLam) (aAnf * bLam + bAnf) linSlack) d' := by
  rw [affineClock_comp]
  exact affine_comp_linear (Nat.mul_pos hAnf hLam) hk

/-- Any constant Fir depth `D` satisfies `D ≤ linearClock 0 (D - 1) d'` for every `d'`. -/
theorem const_le_linearClock (D d' : Nat) :
    D ≤ linearClock 0 (D - 1) d' := by
  unfold linearClock
  omega

/-- A 1-step op (`D = 1`) satisfies `1 ≤ linearClock 0 0 d'` for every `d'`. -/
theorem one_le_linearClock (d' : Nat) :
    1 ≤ linearClock 0 0 d' := by
  unfold linearClock
  omega

/-- Any `valMeasure ≤ (mSlope + 1) * (d' + 1) + mSlack` gives
`valMeasure + H + 1 ≤ linearClock mSlope (mSlack + H + 1) d'`. -/
theorem measure_add_le_linearClock {m mSlope mSlack H d' : Nat}
    (hm : m ≤ linearClock mSlope mSlack d') :
    m + H + 1 ≤ linearClock mSlope (mSlack + H + 1) d' := by
  unfold linearClock at hm ⊢
  omega

/-- Exact `bytes.length ≤ 64 * (d' + 1)` gives `bytes.length + H + 1 ≤ linearClock 63 (H + 1) d'`. -/
theorem bytes64_add_le_linearClock {n H d' : Nat} (hn : n ≤ 64 * (d' + 1)) :
    n + H + 1 ≤ linearClock 63 (H + 1) d' := by
  unfold linearClock
  omega

/-- Exact `sa.length ≤ d'` gives `sa.length + 1 ≤ linearClock 0 0 d'`. -/
theorem len_succ_le_linearClock {n d' : Nat} (hn : n ≤ d') :
    n + 1 ≤ linearClock 0 0 d' := by
  unfold linearClock
  omega

end IxCC.Recheck

/-! ## Section 2: Unconditional Exact Forward Clocks for `Anf.Entry`, `Anf.Prune`, and Plain `closures` -/

namespace IxCC.Anf

open IxCC.Sem (Result ClockMono Sim SimClocked later later_succ)

/-! ### `Anf.Entry`: exact forward clock `id` for internal globals and `(· + 1)` for roots -/

section EntryExactClock

mutual

private theorem eval_extends_step {P E : Program} (hext : Rel.Ident.Extends P E) {k : Nat}
    (ihK : ∀ j < k, ∀ ρ J e v, eval P j ρ J e = .ok v → eval E j ρ J e = .ok v)
    (hBind : ∀ ρ b v, evalBind P k ρ b = .ok v → evalBind E k ρ b = .ok v) :
    ∀ (e : Exp) (ρ : List Val) (J : List JClo) (v : Val),
      eval P k ρ J e = .ok v → eval E k ρ J e = .ok v
  | .bind cc b body, ρ, J, v, h => by
    rw [eval_bind] at h ⊢
    cases hb : evalBind P k ρ b with
    | ok x =>
      rw [hb, Result.bind_ok] at h
      rw [hBind ρ b x hb, Result.bind_ok]
      exact eval_extends_step hext ihK hBind body (x :: ρ) J v h
    | timeout | resource _ | trap | stuck => rw [hb] at h; cases h
  | .join n r jb body, ρ, J, v, h => by
    rw [eval_join'] at h ⊢
    exact eval_extends_step hext ihK hBind body ρ (.mk ρ J n jb r :: J) v h
  | .jump j as, ρ, J, v, h => by
    rw [eval_jump] at h ⊢
    cases hj : J[j]? with
    | none => rw [hj] at h; cases h
    | some jc =>
      rw [hj, Result.ofOption, Result.bind_ok] at h
      simp only [Result.ofOption, Result.bind_ok]
      cases ha : evalAtoms ρ as with
      | none => rw [ha] at h; cases h
      | some vs =>
        rw [ha, Result.ofOption, Result.bind_ok] at h
        simp only [Result.bind_ok]
        obtain ⟨ρ', J', n, jb, r⟩ := jc
        unfold jumpTo at h ⊢
        by_cases hlen : vs.length = n
        · simp only [hlen, ↓reduceIte] at h ⊢
          cases k with
          | zero => cases h
          | succ j' =>
            simp only [later_succ] at h ⊢
            exact ihK j' (Nat.lt_succ_self j') _ _ jb v h
        · simp only [hlen, ↓reduceIte] at h; cases h
  | .case x alts d, ρ, J, v, h => by
    rw [eval_case] at h ⊢
    cases hx : x.eval ρ with
    | none => rw [hx] at h; cases h
    | some xv =>
      rw [hx, Result.ofOption, Result.bind_ok] at h
      simp only [Result.ofOption, Result.bind_ok, hext.known]
      cases hac : xv.asCtor P.known with
      | none => rw [hac] at h; cases h
      | some cf =>
        rw [hac] at h
        exact evalAlts_extends_step hext ihK hBind alts d ρ J cf.1 cf.2 v h
  | .ret a, ρ, J, v, h => by
    rw [eval_ret'] at h ⊢; exact h
  | .tick body, ρ, J, v, h => by
    rw [eval_tick] at h ⊢
    cases k with
    | zero => cases h
    | succ j' =>
      simp only [later_succ] at h ⊢
      exact ihK j' (Nat.lt_succ_self j') ρ J body v h
  | .trap, _, _, _, h => by
    rw [eval_trap'] at h; cases h
termination_by e => sizeOf e

private theorem evalAlts_extends_step {P E : Program} (hext : Rel.Ident.Extends P E) {k : Nat}
    (ihK : ∀ j < k, ∀ ρ J e v, eval P j ρ J e = .ok v → eval E j ρ J e = .ok v)
    (hBind : ∀ ρ b v, evalBind P k ρ b = .ok v → evalBind E k ρ b = .ok v) :
    ∀ (alts : List Alt) (d : Option Exp) (ρ : List Val) (J : List JClo)
      (c : Key.CtorKey) (fs : List Val) (v : Val),
      evalAlts P k ρ J c fs alts d = .ok v → evalAlts E k ρ J c fs alts d = .ok v
  | [], none, _, _, _, _, _, h => by rw [evalAlts_nil] at h; cases h
  | [], some d, ρ, J, _, _, v, h => by
    rw [evalAlts_nil] at h ⊢
    exact eval_extends_step hext ihK hBind d ρ J v h
  | .mk k' n body :: rest, d, ρ, J, c, fs, v, h => by
    rw [evalAlts_cons] at h ⊢
    by_cases hm : k' = c ∧ n = fs.length
    · rw [ite_eq_left hm] at h ⊢
      exact eval_extends_step hext ihK hBind body (fs.reverse ++ ρ) J v h
    · rw [ite_eq_right hm] at h ⊢
      exact evalAlts_extends_step hext ihK hBind rest d ρ J c fs v h
termination_by alts d => sizeOf alts + sizeOf d

end

private theorem eval_extends_exact {P E : Program} (hext : Rel.Ident.Extends P E) :
    ∀ (k : Nat),
      (∀ ρ J e v, eval P k ρ J e = .ok v → eval E k ρ J e = .ok v) ∧
      (∀ ρ b v, evalBind P k ρ b = .ok v → evalBind E k ρ b = .ok v) ∧
      (∀ f vs v, applyN P k f vs = .ok v → applyN E k f vs = .ok v) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hApp : ∀ (len : Nat) (vs : List Val) (f v : Val),
        vs.length ≤ len → applyN P k f vs = .ok v → applyN E k f vs = .ok v := by
      intro len
      induction len with
      | zero =>
        intro vs f v hlen h
        cases vs with
        | nil => rw [applyN_nil'] at h ⊢; exact h
        | cons _ _ => simp at hlen
      | succ len ihLen =>
        intro vs f v hlen h
        cases vs with
        | nil => rw [applyN_nil'] at h ⊢; exact h
        | cons a rest =>
          cases f with
          | clos ρ N b got =>
            rw [applyN_clos] at h ⊢
            cases k with
            | zero => cases h
            | succ j =>
              simp only [later_succ] at h ⊢
              split at h
              · rename_i hlt
                simp only [hlt, ↓reduceIte]
                split at h
                · rename_i hunder
                  simp only [hunder, ↓reduceIte]
                  exact h
                · rename_i hnunder
                  simp only [hnunder, ↓reduceIte]
                  unfold enter at h ⊢
                  cases hev : eval P j (((got ++ a :: rest).take N).reverse ++ ρ) [] b with
                  | ok x =>
                    rw [hev, Result.bind_ok] at h
                    rw [(ihK j (Nat.lt_succ_self j)).1 _ [] b x hev, Result.bind_ok]
                    have hdropLt : (List.drop N (got ++ a :: rest)).length ≤ len := by
                      simp only [List.length_drop, List.length_append, List.length_cons] at hlen ⊢
                      omega
                    exact ihLen (List.drop N (got ++ a :: rest)) x v hdropLt h
                  | timeout | resource _ | trap | stuck => rw [hev] at h; cases h
              · cases h
          | lit _ | box | con _ _ =>
            rw [applyN_not_clos P k _ a rest (by intros; nofun)] at h
            cases h
    have hBind : ∀ (ρ : List Val) (b : Bind) (v : Val),
        evalBind P k ρ b = .ok v → evalBind E k ρ b = .ok v := by
      intro ρ b v h
      cases b with
      | atom a => rw [evalBind_atom] at h ⊢; exact h
      | con c as => rw [evalBind_con] at h ⊢; exact h
      | proj c i x => rw [evalBind_proj] at h ⊢; exact h
      | prim p as =>
        rw [evalBind_prim] at h ⊢
        rw [hext.known]
        exact h
      | fn ps body =>
        cases ps with
        | nil => rw [evalBind_fn_nil] at h; cases h
        | cons _ _ =>
          rw [evalBind_fn _ _ _ _ _ (List.cons_ne_nil _ _)] at h ⊢
          exact h
      | glob g =>
        rw [evalBind_glob] at h ⊢
        cases hg : P.global? g with
        | none => rw [hg] at h; cases h
        | some gd =>
          rw [hg, Result.ofOption, Result.bind_ok] at h
          rw [hext.globals g gd hg, Result.ofOption, Result.bind_ok]
          unfold globVal at h ⊢
          cases hps : gd.ps with
          | nil =>
            simp only [hps] at h ⊢
            cases k with
            | zero => cases h
            | succ j =>
              simp only [later_succ] at h ⊢
              exact (ihK j (Nat.lt_succ_self j)).1 [] [] gd.body v h
          | cons _ _ =>
            simp only [hps] at h ⊢
            exact h
      | call g as =>
        rw [evalBind_call] at h ⊢
        cases hg : P.global? g with
        | none => rw [hg] at h; cases h
        | some gd =>
          rw [hg, Result.ofOption, Result.bind_ok] at h
          rw [hext.globals g gd hg, Result.ofOption, Result.bind_ok]
          cases ha : evalAtoms ρ as with
          | none => rw [ha] at h; cases h
          | some vs =>
            rw [ha, Result.ofOption, Result.bind_ok] at h
            simp only [Result.ofOption, Result.bind_ok]
            unfold callVal at h ⊢
            split at h
            · rename_i hlen
              simp only [hlen, ↓reduceIte]
              cases k with
              | zero => cases h
              | succ j =>
                simp only [later_succ] at h ⊢
                exact (ihK j (Nat.lt_succ_self j)).1 vs.reverse [] gd.body v h
            · cases h
      | app f as =>
        rw [evalBind_app] at h ⊢
        cases hf : f.eval ρ with
        | none => rw [hf] at h; cases h
        | some fv =>
          rw [hf, Result.ofOption, Result.bind_ok] at h
          simp only [Result.ofOption, Result.bind_ok]
          cases ha : evalAtoms ρ as with
          | none => rw [ha] at h; cases h
          | some vs =>
            rw [ha, Result.ofOption, Result.bind_ok] at h
            simp only [Result.bind_ok]
            exact hApp vs.length vs fv v (Nat.le_refl _) h
    exact ⟨fun ρ J e v h => eval_extends_step hext (fun j hj => (ihK j hj).1) hBind e ρ J v h,
      hBind, fun f vs v h => hApp vs.length vs f v (Nat.le_refl _) h⟩

/-- Unconditional exact forward clock `id` for `Anf.run` under `Rel.Ident.Extends P E`. -/
theorem run_extends_exact {P E : Program} (hext : Rel.Ident.Extends P E)
    (g : GlobalId) (xs : List Val) {k : Nat} {v : Val}
    (h : Anf.run P k g xs = .ok v) :
    Anf.run E k g xs = .ok v := by
  rw [run_eq] at h ⊢
  cases hg : evalBind P k [] (.glob g) with
  | ok f =>
    rw [hg, Result.bind_ok] at h
    rw [(eval_extends_exact hext k).2.1 [] (.glob g) f hg, Result.bind_ok]
    exact (eval_extends_exact hext k).2.2 f xs v h
  | timeout | resource _ | trap | stuck => rw [hg] at h; cases h

/-- **Unconditional `SimClocked` for `Anf.Entry.run` on internal globals:**
exact forward clock `id`, exact backward clock `id`! -/
theorem entry_internal_simClocked {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E) (g : GlobalId) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    SimClocked (fun v w => anfBoxObs v = anfBoxObs w) id id
      (fun k => Anf.run P k g xs) (fun k => Anf.run E k g xs) :=
  SimClocked.ofSim_clock (Anf.run_mono E g xs)
    (entry_internal_sim_fo_box hw h g xs hfo).2.2
    fun _ v hv => ⟨v, run_extends_exact (Entry.Proof.run_extends hw h) g xs hv⟩

/-- **Unconditional `SimClocked` for `Anf.Entry.run` on roots:**
exact forward clock `(· + 1)`, exact backward clock `id`! -/
theorem entry_root_simClocked {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    SimClocked (fun v w => anfBoxObs v = anfBoxObs w) (· + 1) id
      (runAt P idx xs) (runAt E idx xs) := by
  refine SimClocked.ofSim_clock (runAt_mono E idx xs)
    (entry_root_sim_fo_box hw h idx xs hfo hdecl) fun k v hv => ?_
  unfold runAt at hv ⊢
  cases hrE : E.roots[idx]? with
  | none =>
    have hrP : P.roots[idx]? = none := by
      rw [List.getElem?_eq_none_iff] at hrE ⊢
      rw [← Entry.Proof.run_roots_length h]; exact hrE
    rw [hrP] at hv; cases hv
  | some r' =>
    obtain ⟨r, n, hrP, hd, hcase⟩ := Entry.Proof.run_root h hrE
    rw [hrP] at hv
    have hE := run_extends_exact (Entry.Proof.run_extends hw h) r xs hv
    rcases hcase with ⟨-, rfl⟩ | hnew
    · exact ⟨v, (Anf.run_mono E r' xs).ok (Nat.le_succ k) hE⟩
    · dsimp only
      rw [Entry.Proof.run_entry (P := P) hnew rfl (hdecl n hd) (k + 1), later_succ]
      exact ⟨v, hE⟩

end EntryExactClock

/-! ### `Anf.Prune`: exact forward clock `id` (pure global-id renaming!) -/

section PruneExactClock

private theorem prune_atom_rel {X : Prune.Proof.Setting} {ρ ρ' : List Val} {a : Atom} {v : Val}
    (hρ : Rel.Pw (Prune.Proof.RV X) ρ ρ') (ha : a.eval ρ = some v) :
    ∃ w, a.eval ρ' = some w ∧ Prune.Proof.RV X v w := by
  cases a with
  | lit l => simp [Atom.eval] at ha ⊢; subst ha; exact .lit
  | box => simp [Atom.eval] at ha ⊢; subst ha; exact .box
  | var i =>
    simp only [Atom.eval] at ha ⊢
    rcases hρ.get i with ⟨h1, _⟩ | ⟨a, b, h1, h2, hab⟩
    · rw [h1] at ha; cases ha
    · rw [h1, Option.some.injEq] at ha; subst ha; exact ⟨b, h2, hab⟩

private theorem prune_atoms_rel {X : Prune.Proof.Setting} {ρ ρ' : List Val} :
    ∀ {as : List Atom} {vs : List Val},
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → evalAtoms ρ as = some vs →
      ∃ ws, evalAtoms ρ' as = some ws ∧ Rel.Pw (Prune.Proof.RV X) vs ws
  | [], vs, _, h => by simp [evalAtoms] at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: rest, vs, hρ, h => by
    rw [evalAtoms_cons] at h
    cases ha : a.eval ρ with
    | none => rw [ha] at h; cases h
    | some x =>
      rw [ha] at h
      cases hr : evalAtoms ρ rest with
      | none => rw [hr] at h; cases h
      | some xs =>
        rw [hr] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨y, hy, hxy⟩ := prune_atom_rel hρ ha
        obtain ⟨ys, hys, hxys⟩ := prune_atoms_rel hρ hr
        exact ⟨y :: ys, by rw [evalAtoms_cons, hy, hys]; rfl, .cons hxy hxys⟩

mutual

private theorem prune_eval_step (X : Prune.Proof.Setting) {k : Nat}
    (ihK : ∀ j < k, ∀ ρ ρ' J J' e v,
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → Prune.Proof.JRV X J J' → Prune.Proof.RefsIn X.S e →
      eval X.P j ρ J e = .ok v →
      ∃ w, eval X.Q j ρ' J' (Prune.Exp.rename X.m e) = .ok w ∧ Prune.Proof.RV X v w)
    (hBind : ∀ ρ ρ' b v,
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → (∀ h ∈ b.refs, X.S.contains h = true) →
      evalBind X.P k ρ b = .ok v →
      ∃ w, evalBind X.Q k ρ' (Prune.Bind.rename X.m b) = .ok w ∧ Prune.Proof.RV X v w) :
    ∀ (e : Exp) (ρ ρ' : List Val) (J J' : List JClo) (v : Val),
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → Prune.Proof.JRV X J J' → Prune.Proof.RefsIn X.S e →
      eval X.P k ρ J e = .ok v →
      ∃ w, eval X.Q k ρ' J' (Prune.Exp.rename X.m e) = .ok w ∧ Prune.Proof.RV X v w
  | .bind cc b body, ρ, ρ', J, J', v, hρ, hJ, hrefs, h => by
    rw [Prune.Exp.rename]
    rw [eval_bind] at h ⊢
    have ⟨hbR, heR⟩ := Prune.Proof.RefsIn.bind hrefs
    cases hb : evalBind X.P k ρ b with
    | ok x =>
      rw [hb, Result.bind_ok] at h
      obtain ⟨y, hy, hxy⟩ := hBind ρ ρ' b x hρ hbR hb
      rw [hy, Result.bind_ok]
      exact prune_eval_step X ihK hBind body (x :: ρ) (y :: ρ') J J' v (.cons hxy hρ) hJ heR h
    | timeout | resource _ | trap | stuck => rw [hb] at h; cases h
  | .join n r jb body, ρ, ρ', J, J', v, hρ, hJ, hrefs, h => by
    rw [Prune.Exp.rename]
    rw [eval_join'] at h ⊢
    have ⟨hjbR, heR⟩ := Prune.Proof.RefsIn.join hrefs
    exact prune_eval_step X ihK hBind body ρ ρ'
      (.mk ρ J n jb r :: J) (.mk ρ' J' n (Prune.Exp.rename X.m jb) r :: J')
      v hρ (.cons hρ hJ hjbR hJ) heR h
  | .jump j as, ρ, ρ', J, J', v, hρ, hJ, _, h => by
    rw [Prune.Exp.rename]
    rw [eval_jump] at h ⊢
    rcases hJ.get j with ⟨hj1, _⟩ | ⟨ρj, ρj', J0, J0', n, jb, r, hj1, hj2, hρj, hJ0, hjbR⟩
    · rw [hj1] at h; cases h
    · rw [hj1, Result.ofOption, Result.bind_ok] at h
      rw [hj2, Result.ofOption, Result.bind_ok]
      cases ha : evalAtoms ρ as with
      | none => rw [ha] at h; cases h
      | some vs =>
        rw [ha, Result.ofOption, Result.bind_ok] at h
        obtain ⟨ws, hws, hvw⟩ := prune_atoms_rel hρ ha
        rw [hws, Result.ofOption, Result.bind_ok]
        unfold jumpTo at h ⊢
        have hlenEq : ws.length = vs.length := hvw.length
        by_cases hlen : vs.length = n
        · simp only [hlen, hlenEq, ↓reduceIte] at h ⊢
          cases k with
          | zero => cases h
          | succ j' =>
            simp only [later_succ] at h ⊢
            have hJnext : Prune.Proof.JRV X
                (if r then .mk ρj J0 n jb r :: J0 else J0)
                (if r then .mk ρj' J0' n (Prune.Exp.rename X.m jb) r :: J0' else J0') := by
              cases r
              · exact hJ0
              · exact .cons hρj hJ0 hjbR hJ0
            exact ihK j' (Nat.lt_succ_self j') _ _ _ _ jb v (hvw.reverse.append hρj) hJnext hjbR h
        · simp only [hlen, ↓reduceIte] at h; cases h
  | .case x alts d, ρ, ρ', J, J', v, hρ, hJ, hrefs, h => by
    rw [Prune.Exp.rename]
    rw [eval_case] at h ⊢
    cases hx : x.eval ρ with
    | none => rw [hx] at h; cases h
    | some xv =>
      rw [hx, Result.ofOption, Result.bind_ok] at h
      obtain ⟨yv, hyv, hxy⟩ := prune_atom_rel hρ hx
      rw [hyv, Result.ofOption, Result.bind_ok, X.known]
      cases hac : xv.asCtor X.P.known with
      | none => rw [hac] at h; cases h
      | some cf =>
        rw [hac] at h
        have hAs : ∃ fs', yv.asCtor X.P.known = some (cf.1, fs') ∧
            Rel.Pw (Prune.Proof.RV X) cf.2 fs' := by
          cases hxy with
          | con hfs =>
            simp only [Val.asCtor, Option.some.injEq] at hac ⊢
            cases hac
            exact ⟨_, rfl, Prune.Proof.pw_of hfs⟩
          | lit =>
            rename_i l
            cases l with
            | str _ => simp [Val.asCtor] at hac
            | nat n =>
              cases n with
              | zero =>
                simp only [Val.asCtor] at hac ⊢
                cases hz : X.P.known.natZero with
                | none => rw [hz] at hac; cases hac
                | some z =>
                  rw [hz] at hac
                  simp only [Option.map_some, Option.some.injEq] at hac
                  cases hac
                  exact ⟨[], rfl, .nil⟩
              | succ n =>
                simp only [Val.asCtor] at hac ⊢
                cases hs : X.P.known.natSucc with
                | none => rw [hs] at hac; cases hac
                | some s =>
                  rw [hs] at hac
                  simp only [Option.map_some, Option.some.injEq] at hac
                  cases hac
                  exact ⟨[.lit (.nat n)], rfl, .cons .lit .nil⟩
          | box | clos _ _ _ => simp [Val.asCtor] at hac
        obtain ⟨fs', hfs', hfsR⟩ := hAs
        rw [hfs']
        have hAltsR : ∀ a ∈ alts, Prune.Proof.RefsIn X.S a.body := fun a ha x hx =>
          hrefs x (by simp [Exp.refs, Prune.Proof.altsRefs_mem ha hx])
        have hOptR : ∀ e', d = some e' → Prune.Proof.RefsIn X.S e' := fun e' he' x hx =>
          hrefs x (by subst he'; simp [Exp.refs, Exp.optRefs, hx])
        exact prune_evalAlts_step X ihK hBind alts d ρ ρ' J J' cf.1 cf.2 fs' v hρ hJ hfsR hAltsR hOptR h
  | .ret a, ρ, ρ', _, _, v, hρ, _, _, h => by
    rw [Prune.Exp.rename]
    rw [eval_ret'] at h ⊢
    cases ha : a.eval ρ with
    | none => rw [ha] at h; cases h
    | some x =>
      rw [ha, Result.ofOption] at h; cases h
      obtain ⟨y, hy, hxy⟩ := prune_atom_rel hρ ha
      exact ⟨y, by simp [hy, Result.ofOption], hxy⟩
  | .tick body, ρ, ρ', J, J', v, hρ, hJ, hrefs, h => by
    rw [Prune.Exp.rename]
    rw [eval_tick] at h ⊢
    cases k with
    | zero => cases h
    | succ j' =>
      simp only [later_succ] at h ⊢
      exact ihK j' (Nat.lt_succ_self j') ρ ρ' J J' body v hρ hJ (Prune.Proof.RefsIn.tick hrefs) h
  | .trap, _, _, _, _, _, _, _, _, h => by
    rw [eval_trap'] at h; cases h
termination_by e => sizeOf e

private theorem prune_evalAlts_step (X : Prune.Proof.Setting) {k : Nat}
    (ihK : ∀ j < k, ∀ ρ ρ' J J' e v,
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → Prune.Proof.JRV X J J' → Prune.Proof.RefsIn X.S e →
      eval X.P j ρ J e = .ok v →
      ∃ w, eval X.Q j ρ' J' (Prune.Exp.rename X.m e) = .ok w ∧ Prune.Proof.RV X v w)
    (hBind : ∀ ρ ρ' b v,
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → (∀ h ∈ b.refs, X.S.contains h = true) →
      evalBind X.P k ρ b = .ok v →
      ∃ w, evalBind X.Q k ρ' (Prune.Bind.rename X.m b) = .ok w ∧ Prune.Proof.RV X v w) :
    ∀ (alts : List Alt) (d : Option Exp) (ρ ρ' : List Val) (J J' : List JClo)
      (c : Key.CtorKey) (fs fs' : List Val) (v : Val),
      Rel.Pw (Prune.Proof.RV X) ρ ρ' → Prune.Proof.JRV X J J' →
      Rel.Pw (Prune.Proof.RV X) fs fs' →
      (∀ a ∈ alts, Prune.Proof.RefsIn X.S a.body) →
      (∀ e', d = some e' → Prune.Proof.RefsIn X.S e') →
      evalAlts X.P k ρ J c fs alts d = .ok v →
      ∃ w, evalAlts X.Q k ρ' J' c fs' (Prune.Exp.renameAlts X.m alts) (Prune.Exp.renameOpt X.m d) = .ok w ∧
        Prune.Proof.RV X v w
  | [], none, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    rw [evalAlts_nil] at h; cases h
  | [], some d, ρ, ρ', J, J', _, _, _, v, hρ, hJ, _, _, hOptR, h => by
    rw [Prune.Exp.renameAlts, Prune.Exp.renameOpt]
    rw [evalAlts_nil] at h ⊢
    exact prune_eval_step X ihK hBind d ρ ρ' J J' v hρ hJ (hOptR d rfl) h
  | .mk k' n body :: rest, d, ρ, ρ', J, J', c, fs, fs', v, hρ, hJ, hfsR, hAltsR, hOptR, h => by
    rw [Prune.Exp.renameAlts]
    rw [evalAlts_cons] at h ⊢
    have hlenEq : fs'.length = fs.length := hfsR.length
    by_cases hm : k' = c ∧ n = fs.length
    · have hm' : k' = c ∧ n = fs'.length := ⟨hm.1, hm.2.trans hlenEq.symm⟩
      rw [ite_eq_left hm] at h
      rw [ite_eq_left hm']
      exact prune_eval_step X ihK hBind body (fs.reverse ++ ρ) (fs'.reverse ++ ρ') J J' v
        (hfsR.reverse.append hρ) hJ (hAltsR _ List.mem_cons_self) h
    · have hnm' : ¬ (k' = c ∧ n = fs'.length) := fun ⟨h1, h2⟩ => hm ⟨h1, h2.trans hlenEq⟩
      rw [ite_eq_right hm] at h
      rw [ite_eq_right hnm']
      exact prune_evalAlts_step X ihK hBind rest d ρ ρ' J J' c fs fs' v hρ hJ hfsR
        (fun a ha => hAltsR a (List.mem_cons_of_mem _ ha)) hOptR h
termination_by alts d => sizeOf alts + sizeOf d

end

private theorem prune_eval_exact (X : Prune.Proof.Setting) :
    ∀ (k : Nat),
      (∀ ρ ρ' J J' e v,
        Rel.Pw (Prune.Proof.RV X) ρ ρ' → Prune.Proof.JRV X J J' → Prune.Proof.RefsIn X.S e →
        eval X.P k ρ J e = .ok v →
        ∃ w, eval X.Q k ρ' J' (Prune.Exp.rename X.m e) = .ok w ∧ Prune.Proof.RV X v w) ∧
      (∀ ρ ρ' b v,
        Rel.Pw (Prune.Proof.RV X) ρ ρ' → (∀ h ∈ b.refs, X.S.contains h = true) →
        evalBind X.P k ρ b = .ok v →
        ∃ w, evalBind X.Q k ρ' (Prune.Bind.rename X.m b) = .ok w ∧ Prune.Proof.RV X v w) ∧
      (∀ f f' vs ws v,
        Prune.Proof.RV X f f' → Rel.Pw (Prune.Proof.RV X) vs ws →
        applyN X.P k f vs = .ok v →
        ∃ w, applyN X.Q k f' ws = .ok w ∧ Prune.Proof.RV X v w) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hApp : ∀ (len : Nat) (vs ws : List Val) (f f' v : Val),
        vs.length ≤ len →
        Prune.Proof.RV X f f' → Rel.Pw (Prune.Proof.RV X) vs ws →
        applyN X.P k f vs = .ok v →
        ∃ w, applyN X.Q k f' ws = .ok w ∧ Prune.Proof.RV X v w := by
      intro len
      induction len with
      | zero =>
        intro vs ws f f' v hlen hf hvs h
        cases vs with
        | cons _ _ => simp at hlen
        | nil =>
          cases hvs
          rw [applyN_nil'] at h ⊢
          cases h
          exact ⟨f', rfl, hf⟩
      | succ len ihLen =>
        intro vs ws f f' v hlen hf hvs h
        cases vs with
        | nil =>
          cases hvs
          rw [applyN_nil'] at h ⊢
          cases h
          exact ⟨f', rfl, hf⟩
        | cons a rest =>
          cases hvs with
          | cons ha hrest =>
            rename_i b ws'
            cases hf with
            | clos hρ hgot hrefs =>
              rename_i ρ ρ' got got' N body
              rw [applyN_clos] at h ⊢
              have hgotLen : got'.length = got.length := (Prune.Proof.pw_of hgot).length
              have hrestLen : ws'.length = rest.length := hrest.length
              cases k with
              | zero => cases h
              | succ j =>
                simp only [later_succ] at h ⊢
                split at h
                · rename_i hlt
                  have hlt' : got'.length < N := by omega
                  simp only [hlt', ↓reduceIte]
                  split at h
                  · rename_i hunder
                    have hunder' : got'.length + (b :: ws').length < N := by simp at hunder ⊢; omega
                    simp only [hunder', ↓reduceIte]
                    cases h
                    exact ⟨_, rfl, .clos hρ (Prune.Proof.of_pw ((Prune.Proof.pw_of hgot).append (.cons ha hrest))) hrefs⟩
                  · rename_i hnunder
                    have hnunder' : ¬ got'.length + (b :: ws').length < N := by simp at hnunder ⊢; omega
                    simp only [hnunder', ↓reduceIte]
                    unfold enter at h ⊢
                    have hall : Rel.Pw (Prune.Proof.RV X) (got ++ a :: rest) (got' ++ b :: ws') :=
                      (Prune.Proof.pw_of hgot).append (.cons ha hrest)
                    have hEnv : Rel.Pw (Prune.Proof.RV X)
                        (((got ++ a :: rest).take N).reverse ++ ρ)
                        (((got' ++ b :: ws').take N).reverse ++ ρ') :=
                      (hall.take N).reverse.append (Prune.Proof.pw_of hρ)
                    cases hev : eval X.P j (((got ++ a :: rest).take N).reverse ++ ρ) [] body with
                    | ok x =>
                      rw [hev, Result.bind_ok] at h
                      obtain ⟨y, hy, hxy⟩ := (ihK j (Nat.lt_succ_self j)).1 _ _ [] [] body x hEnv .nil hrefs hev
                      rw [hy, Result.bind_ok]
                      have hdropLt : (List.drop N (got ++ a :: rest)).length ≤ len := by
                        simp only [List.length_drop, List.length_append, List.length_cons] at hlen ⊢
                        omega
                      exact ihLen (List.drop N (got ++ a :: rest)) (List.drop N (got' ++ b :: ws'))
                        x y v hdropLt hxy (hall.drop N) h
                    | timeout | resource _ | trap | stuck => rw [hev] at h; cases h
                · cases h
            | lit | box | con _ =>
              rw [applyN_not_clos X.P k _ a rest (by intros; nofun)] at h
              cases h
    have hBind : ∀ (ρ ρ' : List Val) (b : Bind) (v : Val),
        Rel.Pw (Prune.Proof.RV X) ρ ρ' → (∀ h ∈ b.refs, X.S.contains h = true) →
        evalBind X.P k ρ b = .ok v →
        ∃ w, evalBind X.Q k ρ' (Prune.Bind.rename X.m b) = .ok w ∧ Prune.Proof.RV X v w := by
      intro ρ ρ' b v hρ hrefs h
      cases b with
      | atom a =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_atom] at h ⊢
        cases ha : a.eval ρ with
        | none => rw [ha] at h; cases h
        | some x =>
          rw [ha, Result.ofOption] at h
          cases h
          obtain ⟨y, hy, hxy⟩ := prune_atom_rel hρ ha
          exact ⟨y, by simp [hy, Result.ofOption], hxy⟩
      | con c as =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_con] at h ⊢
        cases ha : evalAtoms ρ as with
        | none => rw [ha] at h; cases h
        | some vs =>
          rw [ha, Result.ofOption, Result.bind_ok] at h
          cases h
          obtain ⟨ws, hws, hvw⟩ := prune_atoms_rel hρ ha
          exact ⟨.con c ws, by simp [hws, Result.ofOption], .con (Prune.Proof.of_pw hvw)⟩
      | proj c i x =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_proj] at h ⊢
        cases hx : x.eval ρ with
        | none => rw [hx] at h; cases h
        | some xv =>
          rw [hx, Result.ofOption, Result.bind_ok] at h
          obtain ⟨yv, hyv, hxy⟩ := prune_atom_rel hρ hx
          rw [hyv, Result.ofOption, Result.bind_ok]
          cases hxy with
          | con hfs =>
            rename_i c' fs fs'
            unfold projVal at h ⊢
            by_cases hc : c' = c
            · simp only [hc, ↓reduceIte] at h ⊢
              rcases (Prune.Proof.pw_of hfs).get i with ⟨hfi, _⟩ | ⟨fv, fw, hfi, hfw, hvw⟩
              · rw [hfi] at h; cases h
              · rw [hfi, Result.ofOption] at h
                cases h
                exact ⟨fw, by simp [hfw, Result.ofOption], hvw⟩
            · simp only [hc, ↓reduceIte] at h; cases h
          | lit | box | clos _ _ _ => simp [projVal] at h
      | prim p as =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_prim] at h ⊢
        cases ha : evalAtoms ρ as with
        | none => rw [ha] at h; cases h
        | some vs =>
          rw [ha, Result.ofOption, Result.bind_ok] at h
          obtain ⟨ws, hws, hvw⟩ := prune_atoms_rel hρ ha
          rw [hws, Result.ofOption, Result.bind_ok, X.known]
          have hprim := Rel.prim_rel Prune.Proof.base X.P.known p hvw (n := k)
          obtain ⟨_, href⟩ := hprim.fwd k (Nat.le_refl k) (by simp [h])
          rw [h] at href
          cases hpr : primResult X.P.known p ws with
          | ok w =>
            rw [hpr] at href
            cases href with
            | ok hv => exact ⟨w, rfl, hv⟩
          | timeout | trap | stuck => rw [hpr] at href; cases href
          | resource fl =>
            have hne : primResult X.P.known p ws ≠ .resource fl := by
              unfold primResult
              cases natArgs ws with
              | none =>
                cases p with
                | arr op => exact Src.ArrOp.eval_ne_resource (modelOf X.P.known) op ws fl
                | _ => simp [arrResult]
              | some ns =>
                dsimp only
                cases p.sem ns with
                | some r =>
                  cases r with
                  | nat _ => simp
                  | bool b => dsimp only; split <;> simp
                | none =>
                  cases p with
                  | arr op => exact Src.ArrOp.eval_ne_resource (modelOf X.P.known) op ws fl
                  | _ => simp [arrResult]
            exact absurd hpr hne
      | fn ps body =>
        dsimp only [Prune.Bind.rename]
        cases ps with
        | nil => rw [evalBind_fn_nil] at h; cases h
        | cons p0 ps' =>
          rw [evalBind_fn _ _ _ _ _ (List.cons_ne_nil p0 ps')] at h ⊢
          cases h
          exact ⟨_, rfl, .clos (Prune.Proof.of_pw hρ) .nil (fun x hx => hrefs x (by simpa [Bind.refs] using hx))⟩
      | glob g =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_glob] at h ⊢
        have hgS : X.S.contains g = true := hrefs g (by simp [Bind.refs])
        cases hg : X.P.global? g with
        | none => rw [hg] at h; cases h
        | some gd =>
          rw [hg, Result.ofOption, Result.bind_ok] at h
          rw [X.glob g gd hgS hg, Result.ofOption, Result.bind_ok]
          unfold globVal at h ⊢
          cases hps : gd.ps with
          | nil =>
            simp only [hps] at h ⊢
            cases k with
            | zero => cases h
            | succ j =>
              simp only [later_succ] at h ⊢
              exact (ihK j (Nat.lt_succ_self j)).1 [] [] [] [] gd.body v .nil .nil (X.closed g gd hgS hg) h
          | cons _ _ =>
            simp only [hps] at h ⊢
            cases h
            exact ⟨_, rfl, .clos .nil .nil (X.closed g gd hgS hg)⟩
      | call g as =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_call] at h ⊢
        have hgS : X.S.contains g = true := hrefs g (by simp [Bind.refs])
        cases hg : X.P.global? g with
        | none => rw [hg] at h; cases h
        | some gd =>
          rw [hg, Result.ofOption, Result.bind_ok] at h
          rw [X.glob g gd hgS hg, Result.ofOption, Result.bind_ok]
          cases ha : evalAtoms ρ as with
          | none => rw [ha] at h; cases h
          | some vs =>
            rw [ha, Result.ofOption, Result.bind_ok] at h
            obtain ⟨ws, hws, hvw⟩ := prune_atoms_rel hρ ha
            rw [hws, Result.ofOption, Result.bind_ok]
            unfold callVal at h ⊢
            have hlenEq : ws.length = vs.length := hvw.length
            by_cases hlen : vs.length = gd.ps.length
            · simp only [hlenEq, hlen, ↓reduceIte] at h ⊢
              cases k with
              | zero => cases h
              | succ j =>
                simp only [later_succ] at h ⊢
                exact (ihK j (Nat.lt_succ_self j)).1 vs.reverse ws.reverse [] [] gd.body v
                  hvw.reverse .nil (X.closed g gd hgS hg) h
            · simp only [hlen, ↓reduceIte] at h; cases h
      | app f as =>
        dsimp only [Prune.Bind.rename]
        rw [evalBind_app] at h ⊢
        cases hf : f.eval ρ with
        | none => rw [hf] at h; cases h
        | some fv =>
          rw [hf, Result.ofOption, Result.bind_ok] at h
          cases ha : evalAtoms ρ as with
          | none => rw [ha] at h; cases h
          | some vs =>
            rw [ha, Result.ofOption, Result.bind_ok] at h
            obtain ⟨fw, hfw, hfg⟩ := prune_atom_rel hρ hf
            obtain ⟨ws, hws, hvw⟩ := prune_atoms_rel hρ ha
            rw [hfw, Result.ofOption, Result.bind_ok, hws, Result.ofOption, Result.bind_ok]
            exact hApp vs.length vs ws fv fw v (Nat.le_refl _) hfg hvw h
    exact ⟨fun ρ ρ' J J' e v hρ hJ hr h =>
        prune_eval_step X (fun j hj => (ihK j hj).1) hBind e ρ ρ' J J' v hρ hJ hr h,
      hBind, fun f f' vs ws v hf hvs h => hApp vs.length vs ws f f' v (Nat.le_refl _) hf hvs h⟩

/-- **Unconditional `SimClocked` for `Anf.Prune.run` on reachable globals:**
exact forward clock `id`, exact backward clock `id`! -/
theorem prune_global_simClocked {P : Program} (hw : P.WF) (g : GlobalId)
    (hReach : (Prune.reach P (Prune.Proof.fuelOf P) P.roots .leaf).contains g = true)
    (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    SimClocked (fun v w => anfBoxObs v = anfBoxObs w) id id
      (fun k => Anf.run P k g xs)
      (fun k => Anf.run (Prune.run P) k ((Prune.Proof.renOf P).getD g g) xs) := by
  let X := Prune.Proof.setting hw.1 hw.2
  have hxs : Rel.Pw (Prune.Proof.RV X) xs xs :=
    firstOrderVals_pw (R := Prune.Proof.RV X)
      Prune.Proof.base.lit Prune.Proof.base.box
      (fun c fs h => Prune.Proof.base.con c fs fs h) hfo
  refine SimClocked.ofSim_clock (Anf.run_mono (Prune.run P) _ xs)
    (prune_global_sim_fo_box hw g hReach xs hfo).2.2 fun k v hv => ?_
  dsimp only [id]
  rw [run_eq] at hv ⊢
  cases hg : evalBind P k [] (.glob g) with
  | ok f =>
    rw [hg, Result.bind_ok] at hv
    obtain ⟨f', hf', hff'⟩ := (prune_eval_exact X k).2.1 [] [] (.glob g) f .nil
      (fun h hh => by simp [Bind.refs] at hh; subst hh; exact hReach) hg
    rw [Prune.Bind.rename] at hf'
    obtain ⟨w, hw', _⟩ := (prune_eval_exact X k).2.2 f f' xs xs v hff' hxs hv
    have hf'' : evalBind (Prune.run P) k [] (.glob ((Prune.Proof.renOf P).getD g g)) = .ok f' := hf'
    have hw'' : applyN (Prune.run P) k f' xs = .ok w := hw'
    exact ⟨w, by rw [hf'', Result.bind_ok, hw'']⟩
  | timeout | resource _ | trap | stuck => rw [hg] at hv; cases hv

/-- **Unconditional `SimClocked` for `Anf.Pipeline.closures` when `plain decl P = true`:**
exact forward clock `id`, exact backward clock `id`! -/
theorem closures_plain_simClocked {decl : List Nat} {P Q : Program}
    {post : Option Pipeline.PostCert} {cap : Nat}
    (hplain : Pipeline.plain decl P = true)
    (h : Pipeline.closures decl P post cap = .ok Q) (g : GlobalId) (xs : List Val) :
    SimClocked (fun v w => anfBoxObs v = anfBoxObs w) id id
      (fun k => Anf.run P k g xs) (fun k => Anf.run Q k g xs) := by
  unfold Pipeline.closures at h
  simp only [hplain, ↓reduceIte, Except.ok.injEq] at h
  subst h
  exact SimClocked.refl (R := fun v w => anfBoxObs v = anfBoxObs w) (fun _ => rfl) _

end PruneExactClock

end IxCC.Anf

/-! ## Section 3: Universal Semantic & Decidable Fir Clock Compression (`Fir.eval`) -/

namespace IxCC.Fir

open IxCC.Sem (Result ClockMono later later_succ)

/-! ### 3.1 Helper lemmas on `Fir.bindAll` and `Fir.evalArgs` -/

theorem evalArgs_getElem? {ρ : Env} : ∀ {as : List Arg} {vs : List Val} {idx : Nat} {x : Var},
    evalArgs ρ as = some vs → as[idx]? = some (.var x) →
    ∃ v, vs[idx]? = some v ∧ ρ.get? x = some v
  | [], _, _, _, _, h => by simp at h
  | a :: rest, vs, idx, x, he, ha => by
    rw [evalArgs_cons] at he
    cases ha0 : a.eval ρ with
    | none => rw [ha0] at he; cases he
    | some v0 =>
      rw [ha0] at he
      cases hr : evalArgs ρ rest with
      | none => rw [hr] at he; cases he
      | some ws =>
        rw [hr] at he
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at he
        subst he
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨v0, rfl, ha0⟩
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact evalArgs_getElem? hr ha

theorem bindAll_get?_not_mem (ρ : Env) :
    ∀ (ps : List Var) (vs : List Val) {x : Var},
      x ∉ ps → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, v :: vs, x, hnm => by
    simp only [List.mem_cons, not_or] at hnm
    rw [bindAll, bindAll_get?_not_mem (ρ.insert p v) ps vs hnm.2,
      Src.NatMap.get?_insert_ne _ _ hnm.1]

theorem bindAll_get?_of_nodup (ρ : Env) :
    ∀ {ps : List Var} {vs : List Val} {idx : Nat} {x : Var} {v : Val},
      ps.Nodup → ps.length = vs.length → ps[idx]? = some x → vs[idx]? = some v →
      (bindAll ρ ps vs).get? x = some v
  | [], _, _, _, _, _, _, hp, _ => by simp at hp
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | p :: ps, v0 :: vs, idx, x, v, hnd, hlen, hp, hv => by
    rw [List.nodup_cons] at hnd
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp; subst hv
      rw [bindAll, bindAll_get?_not_mem (ρ.insert p v0) ps vs hnd.1, Src.NatMap.get?_insert_self]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hp hv
      rw [bindAll]
      exact bindAll_get?_of_nodup (ρ.insert p v0) hnd.2 (by simpa using hlen) hp hv

theorem lookupJ_mem : ∀ {j : JoinId} {J : List JEntry} {e : JEntry} {rest : List JEntry},
    lookupJ j J = some (e, rest) → e ∈ J ∧ ∀ e' ∈ rest, e' ∈ J
  | _, [], _, _, h => by simp [lookupJ] at h
  | j, e0 :: J, e, rest, h => by
    simp only [lookupJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, fun _ hm => List.mem_cons_of_mem _ hm⟩
    · obtain ⟨hm, hsub⟩ := lookupJ_mem h
      exact ⟨List.mem_cons_of_mem _ hm, fun e' he' => List.mem_cons_of_mem _ (hsub e' he')⟩

/-! ### 3.2 Unified Value Measure (`valMeasure`) & Strict Decrease under `Fir.projVal` -/

/-- Exact recursive-spine / `Nat` measure of a `Fir.Val` with respect to constructor key
`cKey` and recursive field index `recField`:
- For `ByteList` / `List` (`cCons`, `recField = 1`): equals exact list length!
- For `Nat` (`natSucc`, `recField = 0`): equals the exact `Nat` value `n`! -/
def valMeasure (K : Lam.Known) (cKey : Key.CtorKey) (recField : Nat) : Val → Nat
  | .lit (.nat n) => if K.natSucc = some cKey ∧ recField = 0 then n else 0
  | .lit (.str _) => 0
  | .erased => 0
  | .ctor c fs =>
    if c.key = cKey then
      match h : fs[recField]? with
      | some tl => 1 + valMeasure K cKey recField tl
      | none => 0
    else 0
termination_by v => sizeOf v
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
  simp only [Val.ctor.sizeOf_spec]
  omega

/-- Every successful `Fir.projVal P cKey recField v = .ok v'` strictly decreases
`valMeasure P.known cKey recField` by exactly 1 — unconditionally for both
constructor trees (`ByteList`/`List`) and `Nat` literals! -/
theorem valMeasure_proj {P : Program} {cKey : Key.CtorKey} {recField : Nat}
    {v v' : Val} (h : projVal P cKey recField v = .ok v') :
    valMeasure P.known cKey recField v' + 1 = valMeasure P.known cKey recField v := by
  unfold projVal at h
  cases v with
  | ctor c fs =>
    simp only [Val.asCtor] at h
    split at h
    · rename_i hck
      cases hfi : fs[recField]? with
      | none => rw [hfi] at h; cases h
      | some tl =>
        rw [hfi] at h
        simp only [Result.ofOption, Result.ok.injEq] at h
        subst h
        rw [valMeasure]
        simp only [hck, ↓reduceIte]
        split
        · rename_i tl' htl'
          rw [hfi, Option.some.injEq] at htl'
          subst htl'
          omega
        · rename_i hnone
          rw [hfi] at hnone; cases hnone
    · cases h
  | lit l =>
    cases l with
    | str _ => simp [Val.asCtor] at h
    | nat n =>
      cases n with
      | zero =>
        simp only [Val.asCtor] at h
        cases hz : P.known.natZero with
        | none => rw [hz] at h; simp at h
        | some zk =>
          rw [hz] at h
          simp only [Option.map_some] at h
          split at h
          · simp [Result.ofOption] at h
          · cases h
      | succ m =>
        simp only [Val.asCtor] at h
        cases hs : P.known.natSucc with
        | none => rw [hs] at h; simp at h
        | some sk =>
          rw [hs] at h
          simp only [Option.map_some] at h
          split at h
          · rename_i hsk
            subst hsk
            cases recField with
            | zero =>
              simp only [List.getElem?_cons_zero, Result.ofOption, Result.ok.injEq] at h
              subst h
              rw [valMeasure, valMeasure]
              simp [hs]
            | succ r =>
              simp [Result.ofOption] at h
          · cases h
  | erased => simp [Val.asCtor] at h

/-- On a 2-field cons-list value (`cNil` / `cCons`, `recField = 1`), `valMeasure` equals
the exact list length. -/
theorem valMeasure_ofList {K : Lam.Known} {nilC consC : CtorInfo}
    (hne : nilC.key ≠ consC.key) :
    ∀ xs : List Val, valMeasure K consC.key 1 (Val.ofList nilC consC xs) = xs.length
  | [] => by
    rw [Val.ofList, valMeasure]
    simp [hne]
  | x :: rest => by
    rw [Val.ofList, valMeasure]
    simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.length_cons]
    rw [valMeasure_ofList hne rest]
    omega

/-! ### 3.3 Decidable Static Call-Depth Checker (`checkDepthTable`) & Soundness -/

/-- Look up a function's certified static call depth in an association table. -/
def lookupDepth (table : List (FunId × Nat)) (f : FunId) : Option Nat :=
  (table.find? (fun p => p.1 == f)).map (·.2)

mutual

/-- Compute the maximum callee depth needed by `Code`, returning `none` if any
recursive join point (`rec = true`) or uncertified callee appears. -/
def codeStaticDepth (depthOf : FunId → Option Nat) : Code → Option Nat
  | .bind _ (.call f _) k =>
    match depthOf f, codeStaticDepth depthOf k with
    | some df, some dk => some (max df dk)
    | _, _ => none
  | .bind _ _ k => codeStaticDepth depthOf k
  | .jp _ _ rec b k =>
    if rec then none
    else
      match codeStaticDepth depthOf b, codeStaticDepth depthOf k with
      | some db, some dk => some (max db dk)
      | _, _ => none
  | .jmp _ _ => some 0
  | .case _ alts d =>
    match altsStaticDepth depthOf alts, optStaticDepth depthOf d with
    | some da, some dd => some (max da dd)
    | _, _ => none
  | .ret _ => some 0
  | .tcall f _ => depthOf f
  | .trap => some 0

def altsStaticDepth (depthOf : FunId → Option Nat) : List Alt → Option Nat
  | [] => some 0
  | .mk _ b :: rest =>
    match codeStaticDepth depthOf b, altsStaticDepth depthOf rest with
    | some db, some dr => some (max db dr)
    | _, _ => none

def optStaticDepth (depthOf : FunId → Option Nat) : Option Code → Option Nat
  | none => some 0
  | some c => codeStaticDepth depthOf c

end

/-- Decidable kernel-evaluable verifier for a static call-depth table on `P : Fir.Program`:
every `(f, d)` in `table` exists in `P`, has no recursive join points, calls only functions
in `table`, and satisfies `codeStaticDepth + 1 ≤ d` (which automatically forbids cycles!). -/
def checkDepthTable (P : Program) (table : List (FunId × Nat)) : Bool :=
  table.all fun p =>
    match P.fun? p.1 with
    | none => false
    | some fd =>
      match codeStaticDepth (lookupDepth table) fd.body with
      | some dBody => decide (dBody + 1 ≤ p.2)
      | none => false

private theorem lookupDepth_spec {P : Program} {table : List (FunId × Nat)}
    (hchk : checkDepthTable P table = true) {f d : Nat} (hl : lookupDepth table f = some d) :
    ∃ fd dBody, P.fun? f = some fd ∧ codeStaticDepth (lookupDepth table) fd.body = some dBody ∧
      dBody + 1 ≤ d := by
  unfold lookupDepth at hl
  cases hfind : table.find? (fun p => p.1 == f) with
  | none => rw [hfind] at hl; cases hl
  | some p =>
    rw [hfind, Option.map_some, Option.some.injEq] at hl
    have hmem : p ∈ table := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = f := by
      have hsat := List.find?_some hfind
      exact beq_iff_eq.1 hsat
    have hall := List.all_eq_true.1 hchk p hmem
    rw [hp1, hl] at hall
    cases hf : P.fun? f with
    | none => rw [hf] at hall; cases hall
    | some fd =>
      rw [hf] at hall
      dsimp only at hall
      cases hd : codeStaticDepth (lookupDepth table) fd.body with
      | none => rw [hd] at hall; cases hall
      | some dBody =>
        rw [hd] at hall
        exact ⟨fd, dBody, rfl, hd, of_decide_eq_true hall⟩

private def JDepthOk (depthOf : FunId → Option Nat) (dLim : Nat) (J : List JEntry) : Prop :=
  ∀ e ∈ J, e.isRec = false ∧ e.charged = false ∧
    ∃ db, codeStaticDepth depthOf e.body = some db ∧ db ≤ dLim

private theorem eval_compress_staticDepth (P : Program) (depthOf : FunId → Option Nat) (dLim : Nat)
    (hCall : ∀ f df, depthOf f = some df → df ≤ dLim →
      ∀ kAny args w, evalCall P kAny f args = .ok w → evalCall P df f args = .ok w) :
    ∀ (m : Nat) (kAny : Nat) (ρ : Env) (J : List JEntry) (c : Code) (dc : Nat) (w : Val),
      c.size + jweight J ≤ m →
      JDepthOk depthOf dLim J →
      codeStaticDepth depthOf c = some dc → dc ≤ dLim →
      eval P kAny ρ J c = .ok w →
      eval P dLim ρ J c = .ok w := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihM =>
    intro kAny ρ J c dc w hSize hJ hcd hdc hev
    match c with
    | .bind x (.call f as) c' =>
      simp only [codeStaticDepth] at hcd
      cases hdf : depthOf f with
      | none => rw [hdf] at hcd; cases hcd
      | some df =>
        rw [hdf] at hcd
        cases hdk : codeStaticDepth depthOf c' with
        | none => rw [hdk] at hcd; cases hcd
        | some dk =>
          rw [hdk, Option.some.injEq] at hcd
          subst hcd
          rw [eval_bindCall] at hev ⊢
          cases ha : evalArgs ρ as with
          | none => rw [ha] at hev; cases hev
          | some vs =>
            rw [ha, Result.ofOption, Result.bind_ok] at hev
            simp only [Result.ofOption, Result.bind_ok]
            cases hc : evalCall P kAny f vs with
            | ok v =>
              rw [hc, Result.bind_ok] at hev
              have hdfLe : df ≤ dLim := Nat.le_trans (Nat.le_max_left df dk) hdc
              have hdkLe : dk ≤ dLim := Nat.le_trans (Nat.le_max_right df dk) hdc
              have hc' := (evalCall_mono P f vs).ok hdfLe (hCall f df hdf hdfLe kAny vs v hc)
              rw [hc', Result.bind_ok]
              exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
                kAny (ρ.insert x v) J c' dk w (Nat.le_refl _) hJ hdk hdkLe hev
            | timeout | resource _ | trap | stuck => rw [hc] at hev; cases hev
    | .bind x (.arg a) c' =>
      simp only [codeStaticDepth] at hcd
      rw [eval_bind_arg] at hev ⊢
      cases hr : evalRhs P ρ (.arg a) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert x v) J c' dc w (Nat.le_refl _) hJ hcd hdc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind x (.ctor ci as) c' =>
      simp only [codeStaticDepth] at hcd
      rw [eval_bind_ctor] at hev ⊢
      cases hr : evalRhs P ρ (.ctor ci as) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert x v) J c' dc w (Nat.le_refl _) hJ hcd hdc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind x (.proj y ci i) c' =>
      simp only [codeStaticDepth] at hcd
      rw [eval_bind_proj] at hev ⊢
      cases hr : evalRhs P ρ (.proj y ci i) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert x v) J c' dc w (Nat.le_refl _) hJ hcd hdc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind x (.prim op as) c' =>
      simp only [codeStaticDepth] at hcd
      rw [eval_bind_prim] at hev ⊢
      cases hr : evalRhs P ρ (.prim op as) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert x v) J c' dc w (Nat.le_refl _) hJ hcd hdc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .jp j ps rec b c' =>
      simp only [codeStaticDepth] at hcd
      cases rec with
      | true => simp at hcd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcd
        cases hdb : codeStaticDepth depthOf b with
        | none => rw [hdb] at hcd; cases hcd
        | some db =>
          rw [hdb] at hcd
          cases hdk : codeStaticDepth depthOf c' with
          | none => rw [hdk] at hcd; cases hcd
          | some dk =>
            rw [hdk, Option.some.injEq] at hcd
            subst hcd
            rw [eval_jp] at hev ⊢
            let eNew : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := false }
            have hJ' : JDepthOk depthOf dLim (eNew :: J) := by
              intro e' he'
              rcases List.mem_cons.1 he' with rfl | hm
              · exact ⟨rfl, rfl, db, hdb, Nat.le_trans (Nat.le_max_left db dk) hdc⟩
              · exact hJ e' hm
            have hMeas : c'.size + jweight (eNew :: J) < m := by
              simp only [Code.size] at hSize
              simp only [jweight, eNew, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
              omega
            exact ihM (c'.size + jweight (eNew :: J)) hMeas
              kAny ρ (eNew :: J) c' dk w (Nat.le_refl _) hJ' hdk
              (Nat.le_trans (Nat.le_max_right db dk) hdc) hev
    | .jmp j as =>
      rw [eval_jmp] at hev ⊢
      cases hlk : lookupJ j J with
      | none => rw [hlk] at hev; cases hev
      | some p =>
        obtain ⟨e, rest⟩ := p
        rw [hlk, Result.ofOption, Result.bind_ok] at hev
        simp only [Result.ofOption, Result.bind_ok]
        cases ha : evalArgs ρ as with
        | none => rw [ha] at hev; cases hev
        | some vs =>
          rw [ha, Result.ofOption, Result.bind_ok] at hev
          simp only [Result.bind_ok]
          obtain ⟨heMem, hrestSub⟩ := lookupJ_mem hlk
          obtain ⟨hNotRec, hNotCh, db, hdb, hdbLe⟩ := hJ e heMem
          unfold jumpTo at hev ⊢
          split at hev
          · rename_i hlen
            simp only [hlen, ↓reduceIte, hNotCh, Bool.false_eq_true, ↓reduceIte] at hev ⊢
            have hAfter : e.after rest = rest := by simp [JEntry.after, hNotRec]
            have hJrest : JDepthOk depthOf dLim (e.after rest) := by
              rw [hAfter]; exact fun e' he' => hJ e' (hrestSub e' he')
            have hMeas : e.body.size + jweight (e.after rest) < m := by
              have hj := jump_measure hlk hNotCh
              simp only [Code.size] at hj hSize
              omega
            exact ihM (e.body.size + jweight (e.after rest)) hMeas
              kAny (bindAll e.env e.params vs) (e.after rest) e.body db w (Nat.le_refl _)
              hJrest hdb hdbLe hev
          · cases hev
    | .case x alts d =>
      simp only [codeStaticDepth] at hcd
      cases hda : altsStaticDepth depthOf alts with
      | none => rw [hda] at hcd; cases hcd
      | some da =>
        rw [hda] at hcd
        cases hdd : optStaticDepth depthOf d with
        | none => rw [hdd] at hcd; cases hcd
        | some dd =>
          rw [hdd, Option.some.injEq] at hcd
          subst hcd
          rw [eval_case] at hev ⊢
          cases hx : ρ.get? x with
          | none => rw [hx] at hev; cases hev
          | some xv =>
            rw [hx, Result.ofOption, Result.bind_ok] at hev
            simp only [Result.ofOption, Result.bind_ok]
            cases hac : xv.asCtor P.known with
            | none => rw [hac] at hev; cases hev
            | some pk =>
              rw [hac] at hev
              have hAlts : ∀ (as : List Alt) (da' : Nat),
                  Code.altsSize as + Code.optSize d + jweight J < m →
                  altsStaticDepth depthOf as = some da' → da' ≤ dLim →
                  evalAlts P kAny ρ J pk.1 as d = .ok w →
                  evalAlts P dLim ρ J pk.1 as d = .ok w := by
                intro as
                induction as with
                | nil =>
                  intro _ hSz _ _ hevA
                  cases d with
                  | none => rw [evalAlts_nil] at hevA; cases hevA
                  | some cd =>
                    rw [evalAlts_nil] at hevA ⊢
                    simp only [optStaticDepth] at hdd
                    simp only [Code.altsSize, Code.optSize, Nat.zero_add] at hSz
                    exact ihM (cd.size + jweight J) hSz kAny ρ J cd dd w (Nat.le_refl _)
                      hJ hdd (Nat.le_trans (Nat.le_max_right da dd) hdc) hevA
                | cons a rest ihAs =>
                  intro da' hSz hda' hdaLe hevA
                  obtain ⟨key', body⟩ := a
                  simp only [altsStaticDepth] at hda'
                  cases hdb : codeStaticDepth depthOf body with
                  | none => rw [hdb] at hda'; cases hda'
                  | some db =>
                    rw [hdb] at hda'
                    cases hdr : altsStaticDepth depthOf rest with
                    | none => rw [hdr] at hda'; cases hda'
                    | some dr =>
                      rw [hdr, Option.some.injEq] at hda'
                      subst hda'
                      rw [evalAlts_cons] at hevA ⊢
                      split at hevA
                      · rename_i heq
                        simp only [heq, ↓reduceIte]
                        simp only [Code.altsSize] at hSz
                        exact ihM (body.size + jweight J) (by omega) kAny ρ J body db w
                          (Nat.le_refl _) hJ hdb (Nat.le_trans (Nat.le_max_left db dr) hdaLe) hevA
                      · rename_i hne
                        simp only [hne, ↓reduceIte]
                        simp only [Code.altsSize] at hSz
                        exact ihAs dr (by omega) hdr (Nat.le_trans (Nat.le_max_right db dr) hdaLe) hevA
              have hSz0 : Code.altsSize alts + Code.optSize d + jweight J < m := by
                simp only [Code.size] at hSize; omega
              exact hAlts alts da hSz0 hda (Nat.le_trans (Nat.le_max_left da dd) hdc) hev
    | .ret a =>
      rw [eval_ret] at hev ⊢; exact hev
    | .tcall f as =>
      simp only [codeStaticDepth] at hcd
      rw [eval_tcall] at hev ⊢
      cases ha : evalArgs ρ as with
      | none => rw [ha] at hev; cases hev
      | some vs =>
        rw [ha, Result.ofOption, Result.bind_ok] at hev
        simp only [Result.ofOption, Result.bind_ok]
        exact (evalCall_mono P f vs).ok hdc (hCall f dc hcd hdc kAny vs w hev)
    | .trap =>
      rw [eval_trap] at hev; cases hev

/-- **Soundness of `checkDepthTable`**: whenever `checkDepthTable P table = true` and
`lookupDepth table g = some d`, ANY terminating `Fir.run P kAny g args = .ok w`
already terminates at the exact certified clock `d`! -/
theorem fir_run_of_checkDepthTable {P : Program} {table : List (FunId × Nat)}
    (hchk : checkDepthTable P table = true) :
    ∀ {d : Nat} {g : FunId} {kAny : Nat} {args : List Val} {w : Val},
      lookupDepth table g = some d →
      Fir.run P kAny g args = .ok w →
      Fir.run P d g args = .ok w := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihD =>
    intro g kAny args w hl hrun
    obtain ⟨fd, dBody, hfg, hcd, hdLe⟩ := lookupDepth_spec hchk hl
    rw [run_eq, evalCall_of P _ hfg] at hrun ⊢
    unfold callFun at hrun ⊢
    split at hrun
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      cases kAny with
      | zero => cases hrun
      | succ k' =>
        simp only [later_succ] at hrun
        have hBody : eval P dBody (bindAll .leaf (fd.params.map (·.1)) args) [] fd.body = .ok w :=
          eval_compress_staticDepth P (lookupDepth table) dBody
            (fun f df hdf _ kA vs v hc => ihD df (by omega) hdf hc)
            (fd.body.size + jweight []) k' _ [] fd.body dBody w (Nat.le_refl _)
            (fun _ h => by cases h) hcd (Nat.le_refl _) hrun
        have hSucc : callFun P (dBody + 1) fd args = .ok w := by
          unfold callFun
          simp only [hlen, ↓reduceIte, later_succ]
          exact hBody
        have hFin := (callFun_mono P fd args).ok hdLe hSucc
        unfold callFun at hFin
        simp only [hlen, ↓reduceIte] at hFin
        exact hFin
    · cases hrun

/-! ### 3.4 Decidable Structural-Recursion Checker (`checkStructRecFun`) & Soundness -/

/-- Decidable check for a call `(f, as)` inside a structurally-recursive function `g`
with helper static-depth table `depthOf`, recursion parameter index `paramIdx`,
strictly-smaller variable set `ltVars`, and helper depth cap `H`. -/
def checkStructRecCall (depthOf : FunId → Option Nat) (g : FunId) (paramIdx H : Nat)
    (ltVars : List Var) (f : FunId) (as : List Arg) : Bool :=
  if f == g then
    match as[paramIdx]? with
    | some (.var z) => ltVars.contains z
    | _ => false
  else
    match depthOf f with
    | some df => decide (df ≤ H)
    | none => false

mutual

/-- Decidable syntactic checker for structural recursion of function `g` on parameter
`paramIdx` via constructor key `cKey` and recursive field `recField`, with DAG helpers
of depth `≤ H`. Tracks `leVars` (`valMeasure ≤ M`) and `ltVars` (`valMeasure < M`)
soundly across variable shadowing and non-recursive join points. -/
def checkStructRecCode (depthOf : FunId → Option Nat) (g : FunId) (paramIdx : Nat)
    (cKey : Key.CtorKey) (recField H : Nat) (leVars ltVars : List Var) : Code → Bool
  | .bind y (.call f as) c' =>
    let le0 := leVars.filter (· != y)
    let lt0 := ltVars.filter (· != y)
    checkStructRecCall depthOf g paramIdx H ltVars f as &&
      checkStructRecCode depthOf g paramIdx cKey recField H le0 lt0 c'
  | .bind y (.proj z c i) c' =>
    let le0 := leVars.filter (· != y)
    let lt0 := ltVars.filter (· != y)
    let isDec := (c == cKey) && (i == recField) && (leVars.contains z || ltVars.contains z)
    let le1 := if isDec then y :: le0 else le0
    let lt1 := if isDec then y :: lt0 else lt0
    checkStructRecCode depthOf g paramIdx cKey recField H le1 lt1 c'
  | .bind y (.arg (.var z)) c' =>
    let le0 := leVars.filter (· != y)
    let lt0 := ltVars.filter (· != y)
    let le1 := if leVars.contains z || ltVars.contains z then y :: le0 else le0
    let lt1 := if ltVars.contains z then y :: lt0 else lt0
    checkStructRecCode depthOf g paramIdx cKey recField H le1 lt1 c'
  | .bind y _ c' =>
    let le0 := leVars.filter (· != y)
    let lt0 := ltVars.filter (· != y)
    checkStructRecCode depthOf g paramIdx cKey recField H le0 lt0 c'
  | .jp _ ps rec b c' =>
    if rec then false
    else
      let leB := leVars.filter fun v => !ps.contains v
      let ltB := ltVars.filter fun v => !ps.contains v
      checkStructRecCode depthOf g paramIdx cKey recField H leB ltB b &&
        checkStructRecCode depthOf g paramIdx cKey recField H leVars ltVars c'
  | .jmp _ _ => true
  | .case _ alts d =>
    checkStructRecAlts depthOf g paramIdx cKey recField H leVars ltVars alts &&
      checkStructRecOpt depthOf g paramIdx cKey recField H leVars ltVars d
  | .ret _ => true
  | .tcall f as => checkStructRecCall depthOf g paramIdx H ltVars f as
  | .trap => true

def checkStructRecAlts (depthOf : FunId → Option Nat) (g : FunId) (paramIdx : Nat)
    (cKey : Key.CtorKey) (recField H : Nat) (leVars ltVars : List Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    checkStructRecCode depthOf g paramIdx cKey recField H leVars ltVars b &&
      checkStructRecAlts depthOf g paramIdx cKey recField H leVars ltVars rest

def checkStructRecOpt (depthOf : FunId → Option Nat) (g : FunId) (paramIdx : Nat)
    (cKey : Key.CtorKey) (recField H : Nat) (leVars ltVars : List Var) : Option Code → Bool
  | none => true
  | some c => checkStructRecCode depthOf g paramIdx cKey recField H leVars ltVars c

end

/-- Decidable check that a list of `Var`s has no duplicates (for `bindAll` lookup). -/
def varsNodup : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && varsNodup xs

theorem varsNodup_sound : ∀ {xs : List Var}, varsNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [varsNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨?_, varsNodup_sound h.2⟩
    intro hmem
    have : xs.contains x = true := List.elem_eq_true_of_mem hmem
    rw [h.1] at this; cases this

/-- Decidable top-level verifier that function `g` in `P` is structurally recursive on
parameter `paramIdx` (with recursive constructor key `cKey`, field `recField`) and calls
only itself on strictly smaller arguments or certified DAG helpers of depth `≤ H`. -/
def checkStructRecFun (P : Program) (table : List (FunId × Nat)) (g : FunId) (paramIdx : Nat)
    (cKey : Key.CtorKey) (recField H : Nat) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    let pvars := fd.params.map (·.1)
    match pvars[paramIdx]? with
    | none => false
    | some rv =>
      varsNodup pvars &&
        checkStructRecCode (lookupDepth table) g paramIdx cKey recField H [rv] [] fd.body

private def EnvMeasureOk (K : Lam.Known) (cKey : Key.CtorKey) (recField M : Nat)
    (ρ : Env) (leVars ltVars : List Var) : Prop :=
  (∀ v ∈ leVars, ∀ val, ρ.get? v = some val → valMeasure K cKey recField val ≤ M) ∧
  (∀ v ∈ ltVars, ∀ val, ρ.get? v = some val → valMeasure K cKey recField val < M)

private theorem envMeasureOk_insert_shadow {K : Lam.Known} {cKey : Key.CtorKey} {recField M : Nat}
    {ρ : Env} {leVars ltVars : List Var} {y : Var} {vNew : Val}
    (h : EnvMeasureOk K cKey recField M ρ leVars ltVars) :
    EnvMeasureOk K cKey recField M (ρ.insert y vNew)
      (leVars.filter (· != y)) (ltVars.filter (· != y)) := by
  refine ⟨fun v hv val hget => ?_, fun v hv val hget => ?_⟩
  · have ⟨hm, hne⟩ := List.mem_filter.1 hv
    rw [Src.NatMap.get?_insert_ne _ _ (bne_iff_ne.1 hne)] at hget
    exact h.1 v hm val hget
  · have ⟨hm, hne⟩ := List.mem_filter.1 hv
    rw [Src.NatMap.get?_insert_ne _ _ (bne_iff_ne.1 hne)] at hget
    exact h.2 v hm val hget

private theorem envMeasureOk_insert_lt {K : Lam.Known} {cKey : Key.CtorKey} {recField M : Nat}
    {ρ : Env} {leVars ltVars : List Var} {y : Var} {vNew : Val}
    (h : EnvMeasureOk K cKey recField M ρ leVars ltVars)
    (hlt : valMeasure K cKey recField vNew < M) :
    EnvMeasureOk K cKey recField M (ρ.insert y vNew)
      (y :: leVars.filter (· != y)) (y :: ltVars.filter (· != y)) := by
  have hsh := envMeasureOk_insert_shadow (y := y) (vNew := vNew) h
  refine ⟨fun v hv val hget => ?_, fun v hv val hget => ?_⟩
  · rcases List.mem_cons.1 hv with rfl | hm
    · rw [Src.NatMap.get?_insert_self, Option.some.injEq] at hget; subst hget; omega
    · exact hsh.1 v hm val hget
  · rcases List.mem_cons.1 hv with rfl | hm
    · rw [Src.NatMap.get?_insert_self, Option.some.injEq] at hget; subst hget; exact hlt
    · exact hsh.2 v hm val hget

private theorem envMeasureOk_insert_le {K : Lam.Known} {cKey : Key.CtorKey} {recField M : Nat}
    {ρ : Env} {leVars ltVars : List Var} {y : Var} {vNew : Val}
    (h : EnvMeasureOk K cKey recField M ρ leVars ltVars)
    (hle : valMeasure K cKey recField vNew ≤ M) :
    EnvMeasureOk K cKey recField M (ρ.insert y vNew)
      (y :: leVars.filter (· != y)) (ltVars.filter (· != y)) := by
  have hsh := envMeasureOk_insert_shadow (y := y) (vNew := vNew) h
  refine ⟨fun v hv val hget => ?_, hsh.2⟩
  rcases List.mem_cons.1 hv with rfl | hm
  · rw [Src.NatMap.get?_insert_self, Option.some.injEq] at hget; subst hget; exact hle
  · exact hsh.1 v hm val hget

private def JStructOk (P : Program) (depthOf : FunId → Option Nat) (g : FunId)
    (paramIdx : Nat) (cKey : Key.CtorKey) (recField H M : Nat) (J : List JEntry) : Prop :=
  ∀ e ∈ J, e.isRec = false ∧ e.charged = false ∧
    ∃ leJ ltJ,
      (∀ v ∈ leJ, v ∉ e.params) ∧
      (∀ v ∈ ltJ, v ∉ e.params) ∧
      EnvMeasureOk P.known cKey recField M e.env leJ ltJ ∧
      checkStructRecCode depthOf g paramIdx cKey recField H leJ ltJ e.body = true

private theorem eval_compress_structRec (P : Program) (depthOf : FunId → Option Nat)
    (g : FunId) (paramIdx : Nat) (cKey : Key.CtorKey) (recField H M : Nat)
    (hHelp : ∀ f df, depthOf f = some df → df ≤ H →
      ∀ kAny args w, evalCall P kAny f args = .ok w → evalCall P df f args = .ok w)
    (hSelf : ∀ kAny args w,
      valMeasure P.known cKey recField (args.getD paramIdx .erased) < M →
      evalCall P kAny g args = .ok w →
      evalCall P (M + H) g args = .ok w) :
    ∀ (m : Nat) (kAny : Nat) (ρ : Env) (J : List JEntry) (c : Code)
      (leVars ltVars : List Var) (w : Val),
      c.size + jweight J ≤ m →
      EnvMeasureOk P.known cKey recField M ρ leVars ltVars →
      JStructOk P depthOf g paramIdx cKey recField H M J →
      checkStructRecCode depthOf g paramIdx cKey recField H leVars ltVars c = true →
      eval P kAny ρ J c = .ok w →
      eval P (M + H) ρ J c = .ok w := by
  have hCallStep : ∀ (ρ : Env) (leVars ltVars : List Var) (f : FunId) (as : List Arg)
      (kAny : Nat) (vs : List Val) (v : Val),
      EnvMeasureOk P.known cKey recField M ρ leVars ltVars →
      checkStructRecCall depthOf g paramIdx H ltVars f as = true →
      evalArgs ρ as = some vs →
      evalCall P kAny f vs = .ok v →
      evalCall P (M + H) f vs = .ok v := by
    intro ρ leVars ltVars f as kAny vs v hEnv hcc ha hc
    unfold checkStructRecCall at hcc
    by_cases hfg : f = g
    · subst hfg
      simp only [beq_self_eq_true, ↓reduceIte] at hcc
      cases has : as[paramIdx]? with
      | none => rw [has] at hcc; cases hcc
      | some a0 =>
        rw [has] at hcc
        cases a0 with
        | var z =>
          have hzMem : z ∈ ltVars := List.mem_of_elem_eq_true hcc
          obtain ⟨vz, hvz, hgetz⟩ := evalArgs_getElem? ha has
          have hlt : valMeasure P.known cKey recField vz < M := hEnv.2 z hzMem vz hgetz
          have hgetD : vs.getD paramIdx .erased = vz := by
            rw [List.getD_eq_getElem?_getD, hvz]; rfl
          exact hSelf kAny vs v (hgetD ▸ hlt) hc
        | lit _ | erased => cases hcc
    · have hbeq : (f == g) = false := beq_false_of_ne hfg
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcc
      cases hdf : depthOf f with
      | none => rw [hdf] at hcc; cases hcc
      | some df =>
        rw [hdf] at hcc
        have hle : df ≤ H := of_decide_eq_true hcc
        exact (evalCall_mono P f vs).ok (by omega) (hHelp f df hdf hle kAny vs v hc)
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihM =>
    intro kAny ρ J c leVars ltVars w hSize hEnv hJ hcc hev
    match c with
    | .bind y (.call f as) c' =>
      simp only [checkStructRecCode, Bool.and_eq_true] at hcc
      rw [eval_bindCall] at hev ⊢
      cases ha : evalArgs ρ as with
      | none => rw [ha] at hev; cases hev
      | some vs =>
        rw [ha, Result.ofOption, Result.bind_ok] at hev
        simp only [Result.ofOption, Result.bind_ok]
        cases hc : evalCall P kAny f vs with
        | ok v =>
          rw [hc, Result.bind_ok] at hev
          rw [hCallStep ρ leVars ltVars f as kAny vs v hEnv hcc.1 ha hc, Result.bind_ok]
          exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
            kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
            (envMeasureOk_insert_shadow hEnv) hJ hcc.2 hev
        | timeout | resource _ | trap | stuck => rw [hc] at hev; cases hev
    | .bind y (.proj z c i) c' =>
      simp only [checkStructRecCode] at hcc
      rw [eval_bind_proj] at hev ⊢
      cases hr : evalRhs P ρ (.proj z c i) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        by_cases hdec : ((c == cKey) && (i == recField) && (leVars.contains z || ltVars.contains z)) = true
        · simp only [hdec, ↓reduceIte] at hcc
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdec
          obtain ⟨⟨rfl, rfl⟩, hz⟩ := hdec
          rw [evalRhs_proj] at hr
          cases hgz : ρ.get? z with
          | none => rw [hgz] at hr; cases hr
          | some vz =>
            rw [hgz, Result.ofOption, Result.bind_ok] at hr
            have hdecM := valMeasure_proj hr
            have hvzLe : valMeasure P.known c i vz ≤ M := by
              rcases hz with h1 | h2
              · exact hEnv.1 z (List.mem_of_elem_eq_true h1) vz hgz
              · exact Nat.le_of_lt (hEnv.2 z (List.mem_of_elem_eq_true h2) vz hgz)
            have hvLt : valMeasure P.known c i v < M := by omega
            exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
              kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
              (envMeasureOk_insert_lt hEnv hvLt) hJ hcc hev
        · simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hcc
          exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
            kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
            (envMeasureOk_insert_shadow hEnv) hJ hcc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind y (.arg (.var z)) c' =>
      simp only [checkStructRecCode] at hcc
      rw [eval_bind_arg] at hev ⊢
      cases hr : evalRhs P ρ (.arg (.var z)) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        have hgz : ρ.get? z = some v := by
          simp only [evalRhs_arg, Arg.eval] at hr
          cases h : ρ.get? z with
          | none => rw [h] at hr; cases hr
          | some vz => rw [h] at hr; simp [Result.ofOption] at hr; subst hr; rfl
        by_cases hltZ : ltVars.contains z = true
        · simp only [hltZ, Bool.or_true, ↓reduceIte] at hcc
          have hvLt : valMeasure P.known cKey recField v < M :=
            hEnv.2 z (List.mem_of_elem_eq_true hltZ) v hgz
          exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
            kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
            (envMeasureOk_insert_lt hEnv hvLt) hJ hcc hev
        · by_cases hleZ : leVars.contains z = true
          · simp only [hleZ, hltZ, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hcc
            have hvLe : valMeasure P.known cKey recField v ≤ M :=
              hEnv.1 z (List.mem_of_elem_eq_true hleZ) v hgz
            exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
              kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
              (envMeasureOk_insert_le hEnv hvLe) hJ hcc hev
          · have h1 : leVars.contains z = false := Bool.eq_false_iff.2 hleZ
            have h2 : ltVars.contains z = false := Bool.eq_false_iff.2 hltZ
            simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcc
            exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
              kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
              (envMeasureOk_insert_shadow hEnv) hJ hcc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind y (.arg (.lit l)) c' =>
      simp only [checkStructRecCode] at hcc
      rw [eval_bind_arg] at hev ⊢
      cases hr : evalRhs P ρ (.arg (.lit l)) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
          (envMeasureOk_insert_shadow hEnv) hJ hcc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind y (.arg .erased) c' =>
      simp only [checkStructRecCode] at hcc
      rw [eval_bind_arg] at hev ⊢
      cases hr : evalRhs P ρ (.arg .erased) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
          (envMeasureOk_insert_shadow hEnv) hJ hcc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind y (.ctor ci as) c' =>
      simp only [checkStructRecCode] at hcc
      rw [eval_bind_ctor] at hev ⊢
      cases hr : evalRhs P ρ (.ctor ci as) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
          (envMeasureOk_insert_shadow hEnv) hJ hcc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .bind y (.prim op as) c' =>
      simp only [checkStructRecCode] at hcc
      rw [eval_bind_prim] at hev ⊢
      cases hr : evalRhs P ρ (.prim op as) with
      | ok v =>
        rw [hr, Result.bind_ok] at hev
        simp only [Result.bind_ok]
        exact ihM (c'.size + jweight J) (by simp [Code.size] at hSize; omega)
          kAny (ρ.insert y v) J c' _ _ w (Nat.le_refl _)
          (envMeasureOk_insert_shadow hEnv) hJ hcc hev
      | timeout | resource _ | trap | stuck => rw [hr] at hev; cases hev
    | .jp j ps rec b c' =>
      simp only [checkStructRecCode] at hcc
      cases rec with
      | true => simp at hcc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcc
        rw [eval_jp] at hev ⊢
        let eNew : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := false }
        have hJ' : JStructOk P depthOf g paramIdx cKey recField H M (eNew :: J) := by
          intro e' he'
          rcases List.mem_cons.1 he' with rfl | hm
          · refine ⟨rfl, rfl, leVars.filter (fun v => !ps.contains v),
              ltVars.filter (fun v => !ps.contains v), ?_, ?_, ?_, hcc.1⟩
            · intro v hv hpm
              have hnot : (!ps.contains v) = true := (List.mem_filter.1 hv).2
              have hmem : ps.contains v = true := List.elem_eq_true_of_mem hpm
              rw [hmem] at hnot; cases hnot
            · intro v hv hpm
              have hnot : (!ps.contains v) = true := (List.mem_filter.1 hv).2
              have hmem : ps.contains v = true := List.elem_eq_true_of_mem hpm
              rw [hmem] at hnot; cases hnot
            · exact ⟨fun v hv => hEnv.1 v (List.mem_filter.1 hv).1,
                     fun v hv => hEnv.2 v (List.mem_filter.1 hv).1⟩
          · exact hJ e' hm
        have hMeas : c'.size + jweight (eNew :: J) < m := by
          simp only [Code.size] at hSize
          simp only [jweight, eNew, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
          omega
        exact ihM (c'.size + jweight (eNew :: J)) hMeas
          kAny ρ (eNew :: J) c' leVars ltVars w (Nat.le_refl _) hEnv hJ' hcc.2 hev
    | .jmp j as =>
      rw [eval_jmp] at hev ⊢
      cases hlk : lookupJ j J with
      | none => rw [hlk] at hev; cases hev
      | some p =>
        obtain ⟨e, rest⟩ := p
        rw [hlk, Result.ofOption, Result.bind_ok] at hev
        simp only [Result.ofOption, Result.bind_ok]
        cases ha : evalArgs ρ as with
        | none => rw [ha] at hev; cases hev
        | some vs =>
          rw [ha, Result.ofOption, Result.bind_ok] at hev
          simp only [Result.bind_ok]
          obtain ⟨heMem, hrestSub⟩ := lookupJ_mem hlk
          obtain ⟨hNotRec, hNotCh, leJ, ltJ, hDisjLe, hDisjLt, hEnvJ, hBodyOk⟩ := hJ e heMem
          unfold jumpTo at hev ⊢
          split at hev
          · rename_i hlen
            simp only [hlen, ↓reduceIte, hNotCh, Bool.false_eq_true, ↓reduceIte] at hev ⊢
            have hAfter : e.after rest = rest := by simp [JEntry.after, hNotRec]
            have hJrest : JStructOk P depthOf g paramIdx cKey recField H M (e.after rest) := by
              rw [hAfter]; exact fun e' he' => hJ e' (hrestSub e' he')
            have hEnvNext : EnvMeasureOk P.known cKey recField M (bindAll e.env e.params vs) leJ ltJ := by
              refine ⟨fun v hv val hget => ?_, fun v hv val hget => ?_⟩
              · rw [bindAll_get?_not_mem e.env e.params vs (hDisjLe v hv)] at hget
                exact hEnvJ.1 v hv val hget
              · rw [bindAll_get?_not_mem e.env e.params vs (hDisjLt v hv)] at hget
                exact hEnvJ.2 v hv val hget
            have hMeas : e.body.size + jweight (e.after rest) < m := by
              have hj := jump_measure hlk hNotCh
              simp only [Code.size] at hj hSize
              omega
            exact ihM (e.body.size + jweight (e.after rest)) hMeas
              kAny (bindAll e.env e.params vs) (e.after rest) e.body leJ ltJ w (Nat.le_refl _)
              hEnvNext hJrest hBodyOk hev
          · cases hev
    | .case x alts d =>
      simp only [checkStructRecCode, Bool.and_eq_true] at hcc
      rw [eval_case] at hev ⊢
      cases hx : ρ.get? x with
      | none => rw [hx] at hev; cases hev
      | some xv =>
        rw [hx, Result.ofOption, Result.bind_ok] at hev
        simp only [Result.ofOption, Result.bind_ok]
        cases hac : xv.asCtor P.known with
        | none => rw [hac] at hev; cases hev
        | some pk =>
          rw [hac] at hev
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight J < m →
              checkStructRecAlts depthOf g paramIdx cKey recField H leVars ltVars as = true →
              evalAlts P kAny ρ J pk.1 as d = .ok w →
              evalAlts P (M + H) ρ J pk.1 as d = .ok w := by
            intro as
            induction as with
            | nil =>
              intro hSz _ hevA
              cases d with
              | none => rw [evalAlts_nil] at hevA; cases hevA
              | some cd =>
                rw [evalAlts_nil] at hevA ⊢
                simp only [checkStructRecOpt] at hcc
                simp only [Code.altsSize, Code.optSize, Nat.zero_add] at hSz
                exact ihM (cd.size + jweight J) hSz kAny ρ J cd leVars ltVars w (Nat.le_refl _)
                  hEnv hJ hcc.2 hevA
            | cons a rest ihAs =>
              intro hSz hca hevA
              obtain ⟨key', body⟩ := a
              simp only [checkStructRecAlts, Bool.and_eq_true] at hca
              rw [evalAlts_cons] at hevA ⊢
              split at hevA
              · rename_i heq
                simp only [heq, ↓reduceIte]
                simp only [Code.altsSize] at hSz
                exact ihM (body.size + jweight J) (by omega) kAny ρ J body leVars ltVars w
                  (Nat.le_refl _) hEnv hJ hca.1 hevA
              · rename_i hne
                simp only [hne, ↓reduceIte]
                simp only [Code.altsSize] at hSz
                exact ihAs (by omega) hca.2 hevA
          have hSz0 : Code.altsSize alts + Code.optSize d + jweight J < m := by
            simp only [Code.size] at hSize; omega
          exact hAlts alts hSz0 hcc.1 hev
    | .ret a =>
      rw [eval_ret] at hev ⊢; exact hev
    | .tcall f as =>
      simp only [checkStructRecCode] at hcc
      rw [eval_tcall] at hev ⊢
      cases ha : evalArgs ρ as with
      | none => rw [ha] at hev; cases hev
      | some vs =>
        rw [ha, Result.ofOption, Result.bind_ok] at hev
        simp only [Result.ofOption, Result.bind_ok]
        exact hCallStep ρ leVars ltVars f as kAny vs w hEnv hcc ha hev
    | .trap =>
      rw [eval_trap] at hev; cases hev

/-- **Soundness of `checkStructRecFun`**: whenever `checkDepthTable P table = true` and
`checkStructRecFun P table g paramIdx cKey recField H = true`, ANY terminating
`Fir.run P kAny g args = .ok w` already terminates at the explicit clock
`valMeasure P.known cKey recField (args.getD paramIdx .erased) + H + 1`! -/
theorem fir_run_of_checkStructRecFun {P : Program} {table : List (FunId × Nat)}
    {g : FunId} {paramIdx : Nat} {cKey : Key.CtorKey} {recField H : Nat}
    (hTab : checkDepthTable P table = true)
    (hRec : checkStructRecFun P table g paramIdx cKey recField H = true) :
    ∀ {kAny : Nat} {args : List Val} {w : Val},
      Fir.run P kAny g args = .ok w →
      Fir.run P (valMeasure P.known cKey recField (args.getD paramIdx .erased) + H + 1) g args = .ok w := by
  unfold checkStructRecFun at hRec
  cases hfg : P.fun? g with
  | none => rw [hfg] at hRec; cases hRec
  | some fd =>
    rw [hfg] at hRec
    dsimp only at hRec
    cases hrv : (fd.params.map (·.1))[paramIdx]? with
    | none => rw [hrv] at hRec; cases hRec
    | some rv =>
      rw [hrv] at hRec
      simp only [Bool.and_eq_true] at hRec
      have hNodup : (fd.params.map (·.1)).Nodup := varsNodup_sound hRec.1
      have hBodyChk := hRec.2
      suffices hM : ∀ (M : Nat) (kAny : Nat) (args : List Val) (w : Val),
          valMeasure P.known cKey recField (args.getD paramIdx .erased) = M →
          Fir.run P kAny g args = .ok w →
          Fir.run P (M + H + 1) g args = .ok w by
        intro kAny args w hrun
        exact hM _ kAny args w rfl hrun
      intro M
      induction M using Nat.strongRecOn with
      | _ M ihM =>
        intro kAny args w hMeq hrun
        rw [run_eq, evalCall_of P _ hfg] at hrun ⊢
        unfold callFun at hrun ⊢
        split at hrun
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          cases kAny with
          | zero => cases hrun
          | succ k' =>
            simp only [later_succ] at hrun ⊢
            have hIdxLt : paramIdx < args.length := by
              have h1 : paramIdx < (fd.params.map (·.1)).length :=
                (List.getElem?_eq_some_iff.1 hrv).1
              simp only [List.length_map] at h1
              omega
            have hArgGet : args[paramIdx]? = some (args.getD paramIdx .erased) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt]; rfl
            have hEnv0 : EnvMeasureOk P.known cKey recField M
                (bindAll .leaf (fd.params.map (·.1)) args) [rv] [] := by
              refine ⟨fun v hv val hget => ?_, fun _ h => by cases h⟩
              simp only [List.mem_singleton] at hv
              subst hv
              have hb := bindAll_get?_of_nodup .leaf hNodup (by simp [hlen]) hrv hArgGet
              rw [hb, Option.some.injEq] at hget
              subst hget
              omega
            have hHelp : ∀ f df, lookupDepth table f = some df → df ≤ H →
                ∀ kA vs v, evalCall P kA f vs = .ok v → evalCall P df f vs = .ok v :=
              fun f df hdf _ kA vs v hc => fir_run_of_checkDepthTable hTab hdf hc
            have hSelf : ∀ kA vs v,
                valMeasure P.known cKey recField (vs.getD paramIdx .erased) < M →
                evalCall P kA g vs = .ok v →
                evalCall P (M + H) g vs = .ok v := by
              intro kA vs v hlt hc
              have hc' := ihM (valMeasure P.known cKey recField (vs.getD paramIdx .erased))
                hlt kA vs v rfl hc
              exact (evalCall_mono P g vs).ok (by omega) hc'
            exact eval_compress_structRec P (lookupDepth table) g paramIdx cKey recField H M
              hHelp hSelf (fd.body.size + jweight []) k' _ [] fd.body [rv] [] w (Nat.le_refl _)
              hEnv0 (fun _ h => by cases h) hBodyChk hrun
        · cases hrun

/-! ### 3.5 General Semantic Budget Compression (`FirCallBudget`)

For arbitrary multi-level nested recursion (such as full `Blake3Linear`:
`hashByteLoop → mergeLoop / finishFinalBlock → compressNat`), any per-function
budget `B : FunId → List Val → Nat` that locally bounds every reachable call inside
each function body compresses ANY terminating `Fir.run P kAny g args = .ok w`
directly to `Fir.run P (B g args) g args = .ok w`! -/

/-- Semantic clock-budget discipline for a `Fir.Program`: for every terminating
call `evalCall P kAny f args = .ok w`, the body of `f` evaluates at clock `B f args - 1`
whenever every subcall with strictly smaller budget `B f' args' < B f args` is
assumed to terminate at `B f' args'`. Equivalently, `B` is an inductive call-depth
upper bound on `P`. -/
structure FirCallBudget (P : Program) (B : FunId → List Val → Nat) : Prop where
  /-- Every terminating call has positive budget `1 ≤ B f args`. -/
  pos : ∀ {f args kAny w}, evalCall P kAny f args = .ok w → 1 ≤ B f args
  /-- Inductive step: if every call with budget `< b` compresses to its budget,
  then any terminating call with budget `b` compresses to `b`. -/
  step : ∀ (b : Nat),
    (∀ {f' args' k' w'}, B f' args' < b → evalCall P k' f' args' = .ok w' →
      evalCall P (B f' args') f' args' = .ok w') →
    ∀ {f args kAny w}, B f args = b → evalCall P kAny f args = .ok w →
      evalCall P b f args = .ok w

/-- **General Semantic Budget Compression Theorem**: under any `FirCallBudget P B`,
ANY terminating `Fir.run P kAny g args = .ok w` compresses to `Fir.run P (B g args) g args = .ok w`! -/
theorem fir_run_of_callBudget {P : Program} {B : FunId → List Val → Nat}
    (hB : FirCallBudget P B) {g : FunId} {kAny : Nat} {args : List Val} {w : Val}
    (hrun : Fir.run P kAny g args = .ok w) :
    Fir.run P (B g args) g args = .ok w := by
  suffices h : ∀ (b : Nat) {f args kAny w}, B f args = b →
      evalCall P kAny f args = .ok w → evalCall P b f args = .ok w by
    exact h (B g args) rfl hrun
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro f args kAny w hEq hEv
    exact hB.step b (fun hlt hEv' => ih (B _ _) hlt rfl hEv') hEq hEv

/-- Any `checkDepthTable` induces a `FirCallBudget` on certified functions. -/
theorem firCallBudget_of_checkDepthTable {P : Program} {table : List (FunId × Nat)}
    (hchk : checkDepthTable P table = true)
    (B : FunId → List Val → Nat)
    (hAgree : ∀ f args, match lookupDepth table f with | some d => B f args = d | none => True)
    (hIn : ∀ f args kAny w, evalCall P kAny f args = .ok w → (lookupDepth table f).isSome = true) :
    FirCallBudget P B where
  pos {f args kAny w} h := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hIn f args kAny w h)
    have hEq := hAgree f args
    rw [hd] at hEq
    obtain ⟨_, _, _, _, hle⟩ := lookupDepth_spec hchk hd
    omega
  step b _ {f args kAny w} hEq h := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hIn f args kAny w h)
    have hA := hAgree f args
    rw [hd] at hA
    have hdb : d = b := hA.symm.trans hEq
    subst hdb
    exact fir_run_of_checkDepthTable hchk hd h

end IxCC.Fir

/-! ## Section 4: End-to-End Certified Front-to-Fir Explicit Clock-Bound Theorems -/

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Sim SimClocked SimClockedSafe NeverStuck NoResource Obs)

/-! ### 4.1 Explicit Pass-Level Affine/Linear Clock Preservation (`Src → Lam → Anf → Fir`) -/

/-- **End-to-end explicit linear clock preservation (exported roots, exact `ExactDeclaredFO`)**:
given a certified front run `Recheck.runFir cfg P c = .ok f`, an explicit source-level
linear evaluation bound `kSrc ≤ (linSlope + 1) * (d' + 1) + linSlack`, and affine
`Src → Lam` `(aLam, bLam)` and `Lam → Anf` `(aAnf, bAnf)` pass overhead bounds
(`Anf → Fir` has exact 0 overhead `id`!), emits a concrete Fir execution witness
`∃ kFir ≤ (bindSlope + 1) * (d' + 1) + bindSlack` with closed-form `(bindSlope, bindSlack)`. -/
theorem front_fir_forward_linear_of_pass_bounds {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val} {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {aLam bLam aAnf bAnf : Nat} (haLam : 1 ≤ aLam) (haAnf : 1 ≤ aAnf)
    (hLamClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k v, Src.run f.src k root srcArgs = .ok v →
        ∃ v', Lam.run f.lam (affineClock aLam bLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, f.lam.roots[idx]? = some gLam →
      ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, Anf.run f.anf (affineClock aAnf bAnf k) g anfArgs = .ok vAnf)
    {kSrc linSlope linSlack d' : Nat} {vSrc : Src.Value}
    (hkSrc : kSrc ≤ linearClock linSlope linSlack d')
    (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir vAnf w,
      kFir ≤ linearClock (compBindSlope (aAnf * aLam) linSlope)
        (compBindSlack (aAnf * aLam) (aAnf * bLam + bAnf) linSlack) d' ∧
      Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨vAnf, w, hFir, hvr, hRel, hObs, hCtors⟩ :=
    front_fir_structured_forward_clocked_explicit h hsrc hexp hfo hsrcLam hanfFir hexact
      hLamClk hAnfClk hSrcRun
  exact ⟨affineClock aAnf bAnf (affineClock aLam bLam kSrc), vAnf, w,
    two_stage_affine_comp_linear haLam haAnf hkSrc, hFir, hvr, hRel, hObs, hCtors⟩

/-- **End-to-end explicit linear clock preservation (non-exported internal helpers via
`InternalProvenance`)**: emits concrete closed-form `(bindSlope, bindSlack)` into
`Fir.run f.fir kFir fid firArgs = .ok w`! -/
theorem front_fir_internal_forward_linear_of_pass_bounds {cfg : Config} {P : Src.Program}
    {cert : Cert} {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val} {anfArgs : List Anf.Val}
    (hfo : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO))
    (hanfFir : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {aLam bLam aAnf bAnf : Nat} (haLam : 1 ≤ aLam) (haAnf : 1 ≤ aAnf)
    (hLamClk : ∀ k v, Src.run f.src k c srcArgs = .ok v →
      ∃ v', Lam.run f.lam (affineClock aLam bLam k) gLam (anfArgs.map Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ k vLam, Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO) = .ok vLam →
      ∃ vAnf, Anf.run f.anf (affineClock aAnf bAnf k) gAnf anfArgs = .ok vAnf)
    {kSrc linSlope linSlack d' : Nat} {vSrc : Src.Value}
    (hkSrc : kSrc ≤ linearClock linSlope linSlack d')
    (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc) :
    ∃ kFir vAnf w,
      kFir ≤ linearClock (compBindSlope (aAnf * aLam) linSlope)
        (compBindSlack (aAnf * aLam) (aAnf * bLam + bAnf) linSlack) d' ∧
      Fir.run f.fir kFir fid firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨vAnf, w, hFir, hvr, hRel, hObs, hCtors⟩ :=
    front_fir_internal_forward_clocked_explicit h hprov hfo hsrcLam hanfFir har
      hLamClk hAnfClk hSrcRun
  exact ⟨affineClock aAnf bAnf (affineClock aLam bLam kSrc), vAnf, w,
    two_stage_affine_comp_linear haLam haAnf hkSrc, hFir, hvr, hRel, hObs, hCtors⟩

/-! ### 4.2 Unconditional Front-to-Fir Explicit Clock Extraction via `checkDepthTable` (ZERO `hLamClk`/`hAnfClk`!) -/

/-- **Unconditional explicit-clock front-to-Fir theorem for certified DAG functions (exported roots)**:
requires ZERO `hLamClk` / `hAnfClk` hypotheses! Given `Recheck.runFir cfg P c = .ok f`,
any `Src.run f.src kSrc root srcArgs = .ok vSrc`, and a decidable static depth certification
`checkDepthTable f.fir table = true` with `lookupDepth table g = some D`, proves exact
`Fir.run f.fir D g firArgs = .ok w` with `StructuredOutRel` and `Fir.Proof.VR`! -/
theorem front_fir_forward_staticDepth {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {table : List (Fir.FunId × Nat)} {D : Nat}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hLookup : Fir.lookupDepth table g = some D)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir D g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨kAny, w, hFirAny, hRel, hCtors⟩ :=
    front_fir_structured_forward_rel h hsrc hexp hargs hexact hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  exact ⟨vAnf, w, Fir.fir_run_of_checkDepthTable hTab hLookup hFirAny, hvr, hRel, hRel.obs_eq, hCtors⟩

/-- **1-Step Primitive Front-to-Fir Theorem (exported roots)**: when `D = 1` (e.g. any 1-step
`ixvm.prim.*` op!), directly emits `∃ kFir, kFir ≤ (0 + 1) * (d' + 1) + 0 ∧ Fir.run f.fir kFir g firArgs = .ok firOut`
matching `CertifiedBindings23`! -/
theorem front_fir_forward_oneStep_eq {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {table : List (Fir.FunId × Nat)}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hLookup : Fir.lookupDepth table g = some 1)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {firOut : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : Fir.obsV firOut = some o)
    (d' : Nat) :
    ∃ kFir, kFir ≤ linearClock 0 0 d' ∧ Fir.run f.fir kFir g firArgs = .ok firOut := by
  obtain ⟨_, w, hFir, hvrW, _, hObsEq, -⟩ :=
    front_fir_forward_staticDepth h hsrc hexp hargs hexact hTab hLookup hSrcRun
  obtain ⟨vAnf0, hvrOut⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨1, one_le_linearClock d', hwEq ▸ hFir⟩

/-- **Unconditional explicit-clock front-to-Fir theorem for certified DAG internal helpers**
(no `fid ∈ f.fir.exports` required, ZERO `hLamClk`/`hAnfClk`!). -/
theorem front_fir_internal_forward_staticDepth {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {table : List (Fir.FunId × Nat)} {D : Nat}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hLookup : Fir.lookupDepth table fid = some D)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir D fid firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨kAny, vAnf, w, hFirAny, hvr, hRel, hObs, hCtors⟩ :=
    front_fir_internal_forward_vr h hprov hargs har hSrcRun
  exact ⟨vAnf, w, Fir.fir_run_of_checkDepthTable hTab hLookup hFirAny, hvr, hRel, hObs, hCtors⟩

/-- **Internal 1-Step Primitive Front-to-Fir Theorem (`CertifiedBindings23` exact shape)**
for any non-exported internal 1-step `ixvm.prim.*` op! -/
theorem front_fir_internal_forward_oneStep_eq {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {table : List (Fir.FunId × Nat)}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hLookup : Fir.lookupDepth table fid = some 1)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc)
    {firOut : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : Fir.obsV firOut = some o)
    (d' : Nat) :
    ∃ kFir, kFir ≤ linearClock 0 0 d' ∧ Fir.run f.fir kFir fid firArgs = .ok firOut := by
  obtain ⟨_, w, hFir, hvrW, _, hObsEq, -⟩ :=
    front_fir_internal_forward_staticDepth h hprov hargs har hTab hLookup hSrcRun
  obtain ⟨vAnf0, hvrOut⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨1, one_le_linearClock d', hwEq ▸ hFir⟩

/-! ### 4.3 Unconditional Front-to-Fir Explicit Clock Extraction via `checkStructRecFun` (ZERO `hLamClk`/`hAnfClk`!) -/

/-- **Unconditional explicit-clock front-to-Fir theorem for structurally-recursive functions
(exported roots)**: requires ZERO `hLamClk` / `hAnfClk` hypotheses! Compresses
`front_fir_structured_forward_rel` directly to the explicit clock
`valMeasure f.fir.known cKey recField (firArgs.getD paramIdx .erased) + H + 1`! -/
theorem front_fir_forward_structRec {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {table : List (Fir.FunId × Nat)} {paramIdx : Nat} {cKey : Key.CtorKey} {recField H : Nat}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hRec : Fir.checkStructRecFun f.fir table g paramIdx cKey recField H = true)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir
        (Fir.valMeasure f.fir.known cKey recField (firArgs.getD paramIdx .erased) + H + 1)
        g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨kAny, w, hFirAny, hRel, hCtors⟩ :=
    front_fir_structured_forward_rel h hsrc hexp hargs hexact hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  exact ⟨vAnf, w, Fir.fir_run_of_checkStructRecFun hTab hRec hFirAny, hvr, hRel, hRel.obs_eq, hCtors⟩

/-- **Exact `CertifiedBindings23` `hBody` Bridge for Structurally-Recursive Exported Functions**:
given `valMeasure ... ≤ linearClock mSlope mSlack d'` (e.g. `bytes.length ≤ 64 * (d' + 1)`
→ `mSlope = 63, mSlack = 0`; or `sa.length ≤ d'` → `mSlope = 0, mSlack = 0`), emits
`∃ kFir, kFir ≤ (mSlope + 1) * (d' + 1) + (mSlack + H + 1) ∧ Fir.run f.fir kFir g firArgs = .ok firOut`! -/
theorem front_fir_forward_structRec_linear_eq {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {table : List (Fir.FunId × Nat)} {paramIdx : Nat} {cKey : Key.CtorKey} {recField H : Nat}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hRec : Fir.checkStructRecFun f.fir table g paramIdx cKey recField H = true)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {firOut : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : Fir.obsV firOut = some o)
    {mSlope mSlack d' : Nat}
    (hMeas : Fir.valMeasure f.fir.known cKey recField (firArgs.getD paramIdx .erased) ≤
      linearClock mSlope mSlack d') :
    ∃ kFir,
      kFir ≤ linearClock mSlope (mSlack + H + 1) d' ∧
      Fir.run f.fir kFir g firArgs = .ok firOut := by
  obtain ⟨_, w, hFir, hvrW, _, hObsEq, -⟩ :=
    front_fir_forward_structRec h hsrc hexp hargs hexact hTab hRec hSrcRun
  obtain ⟨vAnf0, hvrOut⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨_, measure_add_le_linearClock hMeas, hwEq ▸ hFir⟩

/-- **Unconditional explicit-clock front-to-Fir theorem for structurally-recursive internal helpers**
(no `fid ∈ f.fir.exports` required, ZERO `hLamClk`/`hAnfClk`!). -/
theorem front_fir_internal_forward_structRec {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {table : List (Fir.FunId × Nat)} {paramIdx : Nat} {cKey : Key.CtorKey} {recField H : Nat}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hRec : Fir.checkStructRecFun f.fir table fid paramIdx cKey recField H = true)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc) :
    ∃ vAnf w,
      Fir.run f.fir
        (Fir.valMeasure f.fir.known cKey recField (firArgs.getD paramIdx .erased) + H + 1)
        fid firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      StructuredOutRel f vSrc w ∧
      f.srcObs vSrc = Fir.obsV w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨kAny, vAnf, w, hFirAny, hvr, hRel, hObs, hCtors⟩ :=
    front_fir_internal_forward_vr h hprov hargs har hSrcRun
  exact ⟨vAnf, w, Fir.fir_run_of_checkStructRecFun hTab hRec hFirAny, hvr, hRel, hObs, hCtors⟩

/-- **Exact `CertifiedBindings23` `hBody` Bridge for Structurally-Recursive Internal Helpers**
(no `fid ∈ f.fir.exports` required!). -/
theorem front_fir_internal_forward_structRec_linear_eq {cfg : Config} {P : Src.Program}
    {cert : Cert} {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {table : List (Fir.FunId × Nat)} {paramIdx : Nat} {cKey : Key.CtorKey} {recField H : Nat}
    (hTab : Fir.checkDepthTable f.fir table = true)
    (hRec : Fir.checkStructRecFun f.fir table fid paramIdx cKey recField H = true)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc)
    {firOut : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : Fir.obsV firOut = some o)
    {mSlope mSlack d' : Nat}
    (hMeas : Fir.valMeasure f.fir.known cKey recField (firArgs.getD paramIdx .erased) ≤
      linearClock mSlope mSlack d') :
    ∃ kFir,
      kFir ≤ linearClock mSlope (mSlack + H + 1) d' ∧
      Fir.run f.fir kFir fid firArgs = .ok firOut := by
  obtain ⟨_, w, hFir, hvrW, _, hObsEq, -⟩ :=
    front_fir_internal_forward_structRec h hprov hargs har hTab hRec hSrcRun
  obtain ⟨vAnf0, hvrOut⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨_, measure_add_le_linearClock hMeas, hwEq ▸ hFir⟩

/-! ### 4.4 General Multi-Level Semantic Budget Extraction (Full `Blake3Linear`, etc.) -/

/-- **General Semantic Budget Front-to-Fir Theorem (exported roots, ZERO `hLamClk`/`hAnfClk`)**:
for any `FirCallBudget f.fir B` (including multi-level nested recursion like `Blake3Linear`'s
`hashByteLoop → mergeLoop / finishFinalBlock → compressNat`), emits exact
`Fir.run f.fir (B g firArgs) g firArgs = .ok firOut` with any linear bound
`B g firArgs ≤ linearClock bindSlope bindSlack d'`! -/
theorem front_fir_forward_of_budget_eq {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {B : Fir.FunId → List Fir.Val → Nat} (hB : Fir.FirCallBudget f.fir B)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {firOut : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : Fir.obsV firOut = some o)
    {bindSlope bindSlack d' : Nat}
    (hBound : B g firArgs ≤ linearClock bindSlope bindSlack d') :
    ∃ kFir,
      kFir ≤ linearClock bindSlope bindSlack d' ∧
      Fir.run f.fir kFir g firArgs = .ok firOut := by
  obtain ⟨kAny, _, w, hFirAny, hvrW, hObsEq, -⟩ :=
    front_fir_structured_forward_vr h hsrc hexp hargs hexact hSrcRun
  obtain ⟨vAnf0, hvrOut⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨B g firArgs, hBound, hwEq ▸ Fir.fir_run_of_callBudget hB hFirAny⟩

/-- **General Semantic Budget Front-to-Fir Theorem (non-exported internal helpers,
ZERO `hLamClk`/`hAnfClk`)**. -/
theorem front_fir_internal_forward_of_budget_eq {cfg : Config} {P : Src.Program} {cert : Cert}
    {f : FrontFir} (h : runFir cfg P cert = .ok f)
    {c : Src.CId} {gLam : Lam.GlobalId} {gAnf : Anf.GlobalId} {fid : Fir.FunId}
    (hprov : InternalProvenance f c gLam gAnf fid)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (har : ∀ gd, f.anf.global? gAnf = some gd → firArgs.length = gd.ps.length)
    {B : Fir.FunId → List Fir.Val → Nat} (hB : Fir.FirCallBudget f.fir B)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc c srcArgs = .ok vSrc)
    {firOut : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : Fir.obsV firOut = some o)
    {bindSlope bindSlack d' : Nat}
    (hBound : B fid firArgs ≤ linearClock bindSlope bindSlack d') :
    ∃ kFir,
      kFir ≤ linearClock bindSlope bindSlack d' ∧
      Fir.run f.fir kFir fid firArgs = .ok firOut := by
  obtain ⟨kAny, _, w, hFirAny, hvrW, _, hObsEq, -⟩ :=
    front_fir_internal_forward_vr h hprov hargs har hSrcRun
  obtain ⟨vAnf0, hvrOut⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨B fid firArgs, hBound, hwEq ▸ Fir.fir_run_of_callBudget hB hFirAny⟩

/-! ## Section 5: Kernel-Verified Non-Vacuity Witnesses & Axiom Fences -/

section NonVacuity

private def demoNilCtor : Fir.CtorInfo :=
  { key := .src 0, tag := 0, nobj := 0, fieldKinds := [] }

private def demoConsCtor : Fir.CtorInfo :=
  { key := .src 1, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

/-- Concrete 1-step `Nat.add` Fir function (`fid = 0`) + structurally-recursive
byte-list length Fir function (`fid = 1`, calling `fid = 0` as a depth-1 DAG helper). -/
private def demoAddFun : Fir.Fun :=
  { key := .const 0 []
    params := [(0, .tobj), (1, .tobj)]
    body := .bind 2 (.prim .natAdd [.var 0, .var 1]) (.ret (.var 2))
    vars := 3 }

private def demoLenFun : Fir.Fun :=
  { key := .const 1 []
    params := [(0, .tobj)]
    body := .case 0
      [ .mk (.src 0) (.ret (.lit (.nat 0))),
        .mk (.src 1)
          (.bind 1 (.proj 0 (.src 1) 1)
            (.bind 2 (.call 1 [.var 1])
              (.bind 3 (.call 0 [.var 2, .lit (.nat 1)])
                (.ret (.var 3))))) ]
      none
    vars := 4 }

private def demoFirProg : Fir.Program :=
  { funs := Src.NatMap.ofList [(0, demoAddFun), (1, demoLenFun)]
    size := 2
    exports := [0, 1]
    ctors := []
    known := {} }

/-- Non-vacuity witness 1: `checkDepthTable` certifies `demoAddFun` at exact depth `1` by `rfl`. -/
theorem demo_oneStep_checkDepthTable :
    Fir.checkDepthTable demoFirProg [(0, 1)] = true := rfl

/-- Non-vacuity witness 2: `checkStructRecFun` certifies `demoLenFun` as structurally recursive
on `ByteList` (`cKey = .src 1`, `recField = 1`) with DAG helper depth `H = 1` by `rfl`. -/
theorem demo_structRec_checkStructRecFun :
    Fir.checkStructRecFun demoFirProg [(0, 1)] 1 0 (.src 1) 1 1 = true := rfl

/-- End-to-end concrete compression witness: any terminating run of `demoLenFun` on a list
`xs` compresses to clock `xs.length + 2`! -/
theorem demo_structRec_compress_list (xs : List Fir.Val) {kAny : Nat} {w : Fir.Val}
    (h : Fir.run demoFirProg kAny 1 [Fir.Val.ofList demoNilCtor demoConsCtor xs] = .ok w) :
    Fir.run demoFirProg (xs.length + 2) 1 [Fir.Val.ofList demoNilCtor demoConsCtor xs] = .ok w := by
  have hComp := Fir.fir_run_of_checkStructRecFun demo_oneStep_checkDepthTable
    demo_structRec_checkStructRecFun h
  have hM : Fir.valMeasure demoFirProg.known (.src 1) 1
      (([Fir.Val.ofList demoNilCtor demoConsCtor xs] : List Fir.Val).getD 0 .erased) = xs.length :=
    Fir.valMeasure_ofList (K := demoFirProg.known) (nilC := demoNilCtor) (consC := demoConsCtor)
      (by decide) xs
  rw [hM] at hComp
  exact hComp

end NonVacuity

/-! ### Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

/--
info: 'IxCC.Anf.entry_internal_simClocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Anf.entry_internal_simClocked

/--
info: 'IxCC.Anf.entry_root_simClocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Anf.entry_root_simClocked

/--
info: 'IxCC.Anf.prune_global_simClocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Anf.prune_global_simClocked

/--
info: 'IxCC.Fir.fir_run_of_checkDepthTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Fir.fir_run_of_checkDepthTable

/--
info: 'IxCC.Fir.fir_run_of_checkStructRecFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Fir.fir_run_of_checkStructRecFun

/--
info: 'IxCC.Fir.fir_run_of_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Fir.fir_run_of_callBudget

/--
info: 'IxCC.Recheck.front_fir_forward_linear_of_pass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_forward_linear_of_pass_bounds

/--
info: 'IxCC.Recheck.front_fir_internal_forward_linear_of_pass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_linear_of_pass_bounds

/--
info: 'IxCC.Recheck.front_fir_forward_staticDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_forward_staticDepth

/--
info: 'IxCC.Recheck.front_fir_forward_oneStep_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_forward_oneStep_eq

/--
info: 'IxCC.Recheck.front_fir_internal_forward_staticDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_staticDepth

/--
info: 'IxCC.Recheck.front_fir_internal_forward_oneStep_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_oneStep_eq

/--
info: 'IxCC.Recheck.front_fir_forward_structRec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_forward_structRec

/--
info: 'IxCC.Recheck.front_fir_forward_structRec_linear_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_forward_structRec_linear_eq

/--
info: 'IxCC.Recheck.front_fir_internal_forward_structRec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_structRec

/--
info: 'IxCC.Recheck.front_fir_internal_forward_structRec_linear_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_structRec_linear_eq

/--
info: 'IxCC.Recheck.front_fir_forward_of_budget_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_forward_of_budget_eq

/--
info: 'IxCC.Recheck.front_fir_internal_forward_of_budget_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_internal_forward_of_budget_eq

/--
info: 'IxCC.Recheck.demo_structRec_compress_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms demo_structRec_compress_list

end IxCC.Recheck
