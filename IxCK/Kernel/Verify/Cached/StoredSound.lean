module

public import IxCK.Kernel.Cached.UniformFold
public import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.Verify.Cached.UniformBlock
public import IxCK.Kernel.Verify.Cached.UniformPush
public import IxCK.Kernel.Verify.Cached.InstalledC
public import IxCK.Kernel.Model.Capstone

public section

namespace Ix.Kernel.Cached

open Ix.Kernel.Model Ix.Kernel.Frontend

universe w

variable {md : Mode} {μ : CheckMode} {ev : Evidences md}
variable {V : Type w} [SetTheory V]

private abbrev Acc (md : Mode) := Nat × FEnv md × Array (PendingCheck md)

/-- A successful installation either checked the entire family against its records
or followed the non-inductive path. Only the latter can add a deferred check. -/
private theorem step_cases {p q : Acc md} {s s' : CState md} {d : Declaration md}
    {records : Option (BlockRecords md)}
    (h : annotDeclStepU μ .strict ev p (d, records) s = .ok (q, s')) :
    (∃ block nP, d = .indDecl block nP ∧
      checkIndDeclUFC μ p.2.1 block nP records s = .ok (q.2.1, s') ∧ q.2.2 = p.2.2) ∨
    ((∀ block nP, d ≠ .indDecl block nP) ∧ annotDeclStep μ ev p d s = .ok (q, s')) := by
  cases d with
  | indDecl block nP =>
    simp only [annotDeclStepU] at h
    split at h
    · cases h
    · rename_i fe st hi
      cases h
      exact .inl ⟨block, nP, rfl, hi, rfl⟩
  | _ =>
    right
    refine ⟨fun _ _ hx => (by cases hx), ?_⟩
    simpa only [annotDeclStepU, annotDeclStepUnder_strict] using h

private theorem ordinary_step {env env' : Env md} {d : Declaration md}
    {records : Option (BlockRecords md)} {F : Nat}
    (hne : ∀ block nP, d ≠ .indDecl block nP) (ha : d.anchorMismatch? = none)
    (h : checkDecl μ (fueledOps μ F) ev env d = .ok env') :
    checkDeclU μ (fueledOps μ F) ev env d records = .ok env' := by
  unfold checkDeclU
  rw [ha]
  cases d with
  | indDecl b n => exact (hne b n rfl).elim
  | _ => exact h

private theorem step_run (hμ : μ.verifiedChecks = true)
    {p q final : Acc md} {s s' : CState md} {entry : WithStored md}
    {new : List (PendingCheck md)} {core : CoreConfig}
    (hp : p.2.1 = mkFEnv p.2.1.env) (hq : q.2.1 = mkFEnv q.2.1.env)
    (hm : EnvModelU V μ p.2.1.env)
    (h : annotDeclStepU μ .strict ev p entry s = .ok (q, s'))
    (hc : PushChain q.2.1.env final.2.1)
    (hpend : final.2.2.toList = q.2.2.toList ++ new) (hnd : NodupNames final.2.1.env)
    (hb : ∀ pc ∈ final.2.2.toList, ∃ st, checkPending μ final.2.1 pc { core } = .ok ((), st)) :
    ∃ F, checkDeclU μ (fueledOps μ F) ev p.2.1.env entry.1 entry.2 = .ok q.2.1.env := by
  obtain ⟨d, records⟩ := entry
  rcases step_cases h with ⟨b, n, rfl, hi, -⟩ | ⟨hne, hs⟩
  · rw [hp] at hi
    exact ⟨checkFuel, (checkIndDeclUFC_run μ ev hi).2.2⟩
  · obtain ⟨⟨mp, _⟩, heta⟩ := hm
    have ha := annotDeclStep_anchor_none hs
    obtain ⟨fe, pend, rfl, hstep⟩ := annotDeclStep_ok hs
    obtain ⟨_, _, F, hdecl⟩ :=
      annotStepC_model (V := V) hμ hp hq ⟨⟨mp⟩, heta⟩ ha hstep hc hpend hnd hb
    exact ⟨F, ordinary_step hne ha hdecl⟩

/-- An accepted cached run checks each declaration against the environment produced
by the previous declarations. The available fuel can vary between steps. -/
inductive StoredRun (mode : CheckMode) (ev : Evidences md) :
    Env md → List (WithStored md) → Env md → Prop where
  | nil {env} : StoredRun mode ev env [] env
  | cons {env next final d records rest F}
      (head : checkDeclU mode (fueledOps mode F) ev env d records = .ok next)
      (extendsPrefix : PushChain env (mkFEnv next))
      (tail : StoredRun mode ev next rest final) :
      StoredRun mode ev env ((d, records) :: rest) final

private theorem step_extends {p q : Acc md} {s s' : CState md} {entry : WithStored md}
    {env : Env md} (hp : PushChain env p.2.1)
    (h : annotDeclStepU μ .strict ev p entry s = .ok (q, s')) :
    PushChain env q.2.1 ∧ ∃ new, q.2.2.toList = p.2.2.toList ++ new := by
  obtain ⟨d, records⟩ := entry
  rcases step_cases h with ⟨b, n, rfl, hi, hpend⟩ | ⟨_, hs⟩
  · exact ⟨checkIndDeclUFC_push μ hp b n records s _ _ hi, [], by simp [hpend]⟩
  · obtain ⟨fe, pend, rfl, hstep⟩ := annotDeclStep_ok hs
    exact annotStepC_push μ p.1 hp p.2.2 d s (fe, pend) _ hstep

private theorem install_extends {env : Env md} {ds : List (WithStored md)}
    {p q : Acc md} {s s' : CState md}
    (h : (ds.foldlM (annotDeclStepU μ .strict ev) p) s = .ok (q, s')) (hp : PushChain env p.2.1) :
    PushChain env q.2.1 ∧ ∃ new, q.2.2.toList = p.2.2.toList ++ new := by
  induction ds generalizing p s with
  | nil =>
    change Except.ok (p, s) = _ at h
    cases h
    exact ⟨hp, [], by simp⟩
  | cons d ds ih =>
    simp only [List.foldlM_cons, Bind.bind, StateT.bind] at h
    cases hs : annotDeclStepU μ .strict ev p d s with
    | error e => rw [hs] at h; cases h
    | ok pair =>
      obtain ⟨next, st⟩ := pair
      rw [hs] at h
      obtain ⟨hp', a, ha⟩ := step_extends hp hs
      obtain ⟨hq, b, hb⟩ := ih (p := next) (s := st) h hp'
      exact ⟨hq, a ++ b, by rw [hb, ha, List.append_assoc]⟩

private theorem install_model (hμ : μ.verifiedChecks = true) {ds : List (WithStored md)}
    {p q : Acc md} {s s' : CState md} {core : CoreConfig}
    (h : (ds.foldlM (annotDeclStepU μ .strict ev) p) s = .ok (q, s'))
    (hp : p.2.1 = mkFEnv p.2.1.env) (hm : EnvModelU V μ p.2.1.env)
    (hnd : NodupNames q.2.1.env)
    (hb : ∀ pc ∈ q.2.2.toList, ∃ st, checkPending μ q.2.1 pc { core } = .ok ((), st)) :
    EnvModelU V μ q.2.1.env ∧ StoredRun μ ev p.2.1.env ds q.2.1.env := by
  induction ds generalizing p s with
  | nil =>
    change Except.ok (p, s) = _ at h
    cases h
    exact ⟨hm, .nil⟩
  | cons entry ds ih =>
    obtain ⟨d, records⟩ := entry
    simp only [List.foldlM_cons, Bind.bind, StateT.bind] at h
    cases hs : annotDeclStepU μ .strict ev p (d, records) s with
    | error e => rw [hs] at h; cases h
    | ok pair =>
      obtain ⟨next, st⟩ := pair
      rw [hs] at h
      have rest : (ds.foldlM (annotDeclStepU μ .strict ev) next) st = .ok (q, s') := h
      have hn := (step_extends (PushChain.self hp) hs).1.canon
      obtain ⟨hc, _, hpend⟩ := install_extends rest (PushChain.self hn)
      obtain ⟨F, hr⟩ := step_run hμ hp hn hm hs hc hpend hnd hb
      obtain ⟨⟨mp, cover⟩, eta⟩ := hm
      have hm' := declStep_preservesU hμ mp cover eta (checkDeclU_run hr)
      obtain ⟨hfinal, htail⟩ := ih rest hn hm'
      have hpush := (step_extends (PushChain.self hp) hs).1
      exact ⟨hfinal, .cons hr (by simpa only [← hn] using hpush) htail⟩

/-- Every deferred check runs in the prefix in which its declaration was installed.
The result carries the uniform model invariant and a reference run over the exact pairs. -/
theorem checkDeclsStored_sound (V : Type w) [SetTheory V] (hμ : μ.verifiedChecks = true)
    {ds : Array (WithStored md)} {cfg : FoldConfig} {env : Env md}
    (h : checkDeclsStored μ .strict ev ds cfg = .ok env) :
    EnvModelU V μ env ∧ StoredRun μ ev Env.empty ds.toList env ∧
      checkUnits (ds.map Prod.fst) = .ok () := by
  unfold checkDeclsStored at h
  rw [← Array.foldlM_toList] at h
  cases hr : (ds.toList.foldlM (annotDeclStepU μ .strict ev) (0, mkFEnv Env.empty, #[]))
      { core := cfg.core } with
  | error => rw [hr] at h; cases h
  | ok pair =>
    obtain ⟨⟨n, fe, pend⟩, s⟩ := pair
    rw [hr] at h
    change (checkPendingTasks μ fe pend cfg.workers cfg.core >>= fun _ =>
      checkUnits (ds.map Prod.fst) >>= fun _ => pure fe.env) = _ at h
    rw [checkPendingTasks_eq] at h
    cases hb : checkPendingList μ fe pend.toList cfg.core with
    | error => rw [hb] at h; cases h
    | ok u =>
      rw [hb] at h
      change (checkUnits (ds.map Prod.fst) >>= fun _ => pure fe.env) = _ at h
      cases hu : checkUnits (ds.map Prod.fst) with
      | error => rw [hu] at h; cases h
      | ok =>
        rw [hu] at h
        obtain rfl : fe.env = env := Except.ok.inj h
        have nd := (install_extends hr (PushChain.refl Env.empty)).1.2.2 List.nodup_nil
        obtain ⟨hm, hs⟩ := install_model (V := V) hμ hr rfl EnvModelU.empty nd
          (checkPendingList_records μ fe cfg.core pend.toList hb)
        exact ⟨hm, hs, rfl⟩

end Ix.Kernel.Cached
