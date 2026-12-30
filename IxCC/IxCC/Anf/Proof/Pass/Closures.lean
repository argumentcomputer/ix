import IxCC.Anf.Pipeline.Closures
import IxCC.Anf.Proof.Entry
import IxCC.Anf.Proof.Pass.Pipeline
import IxCC.Anf.Proof.Pass.FirstOrder
import IxCC.Anf.Proof.Pass.DeadParam
import IxCC.Anf.Proof.Defun.Narrow
import IxCC.Fir.Proof.FirstOrder

/-! # The closures step is correct

`closures_correct`: on a program whose ids are `0 … size - 1` (what the
certificate's middle end gives, `run_wf`), the closures step's output has
that shape, is first order, and refines its input on every input of the
declared count: unchanged when plain; otherwise the entries refine on those
inputs (`Entry.Proof.run_refines`), make them inputs of exactly their root's
arity (`Entry.Proof.run_exactArity`), on which P8 refines (`Defun.Proof.correct`),
and the post-P8 optimization steps (`runPost`: known-dispatch P2 shrink, post-P8
P3 inline, pruning, P9 flow-directed dispatch narrowing, P5 dead-parameter
stripping, and the size check) each preserve `WF`, `FirstOrder`, tables, and
refine their input.

`fir.closures` is unreachable after the step (`closures_lower_ne_closures`),
and the step changes nothing that `Fir.lower` accepted with its roots at
their declared counts (`closures_of_lower`). The pinned keys are kept and
the constructor table only grows by closure rows (`closures_tables`), which
is what the readback reads. -/

set_option autoImplicit false

namespace IxCC.Anf.Pipeline.Proof

open IxCC.Anf.PassProof

/-! ## Post-P8 step tables (strictly `[propext]`, no `Classical.choice`) -/

private theorem shrink_tables {p : Shrink.Params} {c : Shrink.Cert} {P Q : Program}
    (h : Shrink.run p c P = .ok Q) : Q.known = P.known ∧ Q.ctors = P.ctors := by
  unfold Shrink.run at h
  obtain ⟨gs, -, h⟩ := Lam.ModesOk.bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

private theorem inline_tables {P Q : Program} {r : Inline.Round} {f : Walk.Fires}
    (h : Inline.round P r = .ok (Q, f)) : Q.known = P.known ∧ Q.ctors = P.ctors := by
  unfold Inline.round at h
  obtain ⟨rs, -, h⟩ := Lam.ModesOk.bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

theorem postStep_tables {prm : Shrink.Params} {s : PostStep} {P Q : Program} {cap : Nat}
    (h : s.run prm P cap = .ok Q) : Q.known = P.known ∧ Q.ctors = P.ctors := by
  cases s with
  | shrink c =>
    simp only [PostStep.run] at h
    split at h
    · obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [checkGlobalNodes_ok hc]
      exact shrink_tables hs
    · cases h
  | inline r =>
    simp only [PostStep.run] at h
    split at h
    · obtain ⟨x, hr, hc⟩ := Lam.ModesOk.bind_ok h
      rw [checkGlobalNodes_ok hc]
      exact inline_tables hr
    · cases h
  | prune =>
    simp only [PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact prune_tables P
  | narrow c =>
    simp only [PostStep.run] at h
    rw [checkReachable_ok h]
    have hp := prune_tables (Defun.Narrow.run c P)
    have ht := Defun.Narrow.Proof.run_tables c P
    exact ⟨hp.1.trans ht.1, hp.2.trans ht.2.1⟩
  | deadParam =>
    simp only [PostStep.run] at h
    rw [checkGlobalNodes_ok h]
    exact DeadParam.Proof.run_tables P

theorem postSteps_tables (prm : Shrink.Params) {cap : Nat} :
    ∀ (steps : List PostStep) (P Q : Program),
      steps.foldlM (fun Q s => s.run prm Q cap) P = .ok Q →
      Q.known = P.known ∧ Q.ctors = P.ctors
  | [], P, Q, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | s :: rest, P, Q, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hk1, hc1⟩ := postStep_tables h1
    obtain ⟨hk2, hc2⟩ := postSteps_tables prm rest P1 Q h2
    exact ⟨hk2.trans hk1, hc2.trans hc1⟩

theorem runPost_tables {pc : PostCert} {P Q : Program} {cap : Nat} (h : runPost pc P cap = .ok Q) :
    Q.known = P.known ∧ Q.ctors = P.ctors := by
  unfold runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [checkGlobalNodes_ok h]
    exact ⟨rfl, rfl⟩
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · rw [checkGlobalNodes_ok h2]
      exact postSteps_tables pc.shrink (s :: rest) P P1 h1
    · cases h2

/-! ## Post-P8 step correctness (`WF`, `FirstOrder`, `Sem.Refines`) -/

theorem postStep_correct (prm : Shrink.Params) (s : PostStep) (P Q : Program) {cap : Nat}
    (hw : P.WF) (hfo : Anf.FirstOrder P) (h : s.run prm P cap = .ok Q) :
    Q.WF ∧ Anf.FirstOrder Q ∧ Sem.Refines P Q := by
  cases s with
  | shrink c =>
    simp only [PostStep.run] at h
    split at h
    · obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [checkGlobalNodes_ok hc]
      obtain ⟨hw1, href⟩ := Shrink.Proof.run_refines hw hs
      exact ⟨hw1, shrink_firstOrder hw hfo hs, href⟩
    · cases h
  | inline r =>
    simp only [PostStep.run] at h
    split at h
    · obtain ⟨⟨P1, f⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      rw [checkGlobalNodes_ok hc]
      obtain ⟨hw1, href⟩ := Inline.Proof.round_refines hw hr
      exact ⟨hw1, inline_firstOrder hw hfo hr, href⟩
    · cases h
  | prune =>
    simp only [PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hw1, href⟩ := Prune.Proof.run_refines hw
    exact ⟨hw1, prune_firstOrder hw hfo, href⟩
  | narrow c =>
    simp only [PostStep.run] at h
    rw [checkReachable_ok h]
    obtain ⟨hw1, href1⟩ := Defun.Narrow.Proof.run_refines (c := c) hw
    have hfo1 := Defun.Narrow.Proof.run_firstOrder (c := c) hw hfo
    obtain ⟨hw2, href2⟩ := Prune.Proof.run_refines hw1
    exact ⟨hw2, prune_firstOrder hw1 hfo1, href1.trans href2⟩
  | deadParam =>
    simp only [PostStep.run] at h
    rw [checkGlobalNodes_ok h]
    obtain ⟨hw1, href⟩ := DeadParam.Proof.run_refines hw
    exact ⟨hw1, DeadParam.Proof.run_firstOrder hw hfo, href⟩

theorem postSteps_correct (prm : Shrink.Params) {cap : Nat} :
    ∀ (steps : List PostStep) (P Q : Program),
      P.WF → Anf.FirstOrder P →
      steps.foldlM (fun Q s => s.run prm Q cap) P = .ok Q →
      Q.WF ∧ Anf.FirstOrder Q ∧ Sem.Refines P Q
  | [], P, Q, hw, hfo, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hw, hfo, Sem.Refines.refl P⟩
  | s :: rest, P, Q, hw, hfo, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hfo1, href1⟩ := postStep_correct prm s P P1 hw hfo h1
    obtain ⟨hw2, hfo2, href2⟩ := postSteps_correct prm rest P1 Q hw1 hfo1 h2
    exact ⟨hw2, hfo2, href1.trans href2⟩

theorem runPost_firstOrder {pc : PostCert} {P Q : Program} {cap : Nat}
    (hfo : Anf.FirstOrder P) (h : runPost pc P cap = .ok Q) : Anf.FirstOrder Q := by
  unfold runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [checkGlobalNodes_ok h]
    exact hfo
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, _, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · next hfo1 =>
      rw [checkGlobalNodes_ok h2]
      exact hfo1
    · cases h2

theorem runPost_correct {pc : PostCert} {P Q : Program} {cap : Nat}
    (hw : P.WF) (hfo : Anf.FirstOrder P) (h : runPost pc P cap = .ok Q) :
    Q.WF ∧ Anf.FirstOrder Q ∧ Sem.Refines P Q := by
  unfold runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [checkGlobalNodes_ok h]
    exact ⟨hw, hfo, Sem.Refines.refl P⟩
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · rw [checkGlobalNodes_ok h2]
      exact postSteps_correct pc.shrink (s :: rest) P P1 hw hfo h1
    · cases h2

/-! ## The closures step -/

/-- The certificate's middle end gives ids `0 … size - 1`. -/
theorem run_wf {cert : Cert} {L : Lam.Program} {Q : Program} {cap : Nat} (h : run cert L cap = .ok Q) : Q.WF := by
  unfold run at h
  obtain ⟨P, h1, h2⟩ := Lam.ModesOk.bind_ok h
  obtain ⟨P0, h0, hc⟩ := Lam.ModesOk.bind_ok h1
  obtain ⟨L', hl, h0⟩ := Lam.ModesOk.bind_ok h0
  rw [← checkLamNodes_ok hl] at h0
  have hP : P = P0 := checkGlobalNodes_ok hc
  rw [hP] at h2
  exact (steps_correct cert.shrink cert.steps P0 Q (fun _ _ => .inr spec_correct) (convert_wf h0) h2).1

theorem closures_of_plain {decl : List Nat} {P : Program} {post : Option PostCert} {cap : Nat}
    (h : plain decl P = true) : closures decl P post cap = .ok P := by
  simp [closures, h]

/-- What a successful step is made of. -/
theorem closures_cases {decl : List Nat} {P Q : Program} {post : Option PostCert} {cap : Nat}
    (h : closures decl P post cap = .ok Q) :
    (plain decl P = true ∧ Q = P) ∨
      ∃ E Q8 pc, Entry.run decl P = .ok E ∧ Anf.defun E cap = .ok Q8 ∧ runPost pc Q8 cap = .ok Q := by
  unfold closures at h
  split at h
  · rename_i hp
    cases h
    exact .inl ⟨hp, rfl⟩
  · right
    obtain ⟨E, hE, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨Q8, h8, hr⟩ := Lam.ModesOk.bind_ok h2
    refine ⟨E, Q8, _, ?_, h8, hr⟩
    cases he : Entry.run decl P with
    | error e => rw [he] at hE; cases hE
    | ok E' => rw [he] at hE; cases hE; rfl

/-- The output of the step is first order. -/
theorem closures_firstOrder {decl : List Nat} {P Q : Program} {post : Option PostCert} {cap : Nat}
    (h : closures decl P post cap = .ok Q) : Anf.FirstOrder Q := by
  rcases closures_cases h with ⟨hp, rfl⟩ | ⟨E, Q8, pc, -, h8, hr⟩
  · simp only [plain, Bool.and_eq_true] at hp
    exact hp.1
  · exact runPost_firstOrder (Defun.Proof.defun_firstOrder h8) hr

/-- **The closures step is correct**: ids `0 … size - 1`, first order, and
a refinement of its input on every input of the declared count. -/
theorem closures_correct {decl : List Nat} {P Q : Program} {post : Option PostCert} {cap : Nat}
    (hw : P.WF) (h : closures decl P post cap = .ok Q) :
    Q.WF ∧ Anf.FirstOrder Q ∧ Sem.RefinesOn (Entry.DeclExact decl) P Q := by
  rcases closures_cases h with ⟨hp, rfl⟩ | ⟨E, Q8, pc, he, h8, hr⟩
  · simp only [plain, Bool.and_eq_true] at hp
    exact ⟨hw, hp.1, (Sem.Refines.refl _).on _⟩
  · have hwE := Entry.Proof.run_wf hw he
    have h8c := Defun.Proof.step_correct hwE h8
    have h8fo := Defun.Proof.defun_firstOrder h8
    obtain ⟨hwQ, hfoQ, hpostR⟩ := runPost_correct h8c.1 h8fo hr
    refine ⟨hwQ, hfoQ, ?_⟩
    exact ((Entry.Proof.run_refines hw he).trans
      (h8c.2.mono fun i hi => Entry.Proof.run_exactArity hw he hi)).trans_refines hpostR

theorem rows_keys : ∀ (srcs : List Defun.Source) (tag : Nat), ∀ r ∈ Defun.rows srcs tag,
    ∃ f j, r.key = .clo f j
  | [], _, r, h => by simp [Defun.rows] at h
  | s :: ss, tag, r, h => by
    simp only [Defun.rows, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨j, -, rfl⟩ | h
    · exact ⟨s.key, j, rfl⟩
    · exact rows_keys ss _ r h

/-- What the readback reads is kept: the pinned keys, and the constructor
table up to closure rows appended. -/
theorem closures_tables {decl : List Nat} {P Q : Program} {post : Option PostCert} {cap : Nat}
    (h : closures decl P post cap = .ok Q) :
    Q.known = P.known ∧ ∃ rs, Q.ctors = P.ctors ++ rs ∧ ∀ r ∈ rs, ∃ f j, r.key = .clo f j := by
  rcases closures_cases h with ⟨-, rfl⟩ | ⟨E, Q8, pc, he, h8, hr⟩
  · exact ⟨rfl, [], by simp, by simp⟩
  · obtain ⟨hpk, hpct⟩ := runPost_tables hr
    obtain ⟨hk, hct⟩ := Entry.Proof.run_tables he
    obtain ⟨gs, acc, parents, -, rfl⟩ := Defun.Proof.run_ran (Defun.Proof.defun_run h8)
    exact ⟨hpk.trans hk, _, by rw [hpct, ← hct]; rfl, rows_keys _ _⟩

/-- **`fir.closures` is unreachable after the closures step.** -/
theorem closures_lower_ne_closures {decl : List Nat} {P Q : Program} {post : Option PostCert} {cap : Nat}
    (h : closures decl P post cap = .ok Q)
    (fns apps globs : List GlobalId) : Fir.lower Q ≠ .error (.closures fns apps globs) :=
  Fir.Proof.lower_ne_closures (closures_firstOrder h) fns apps globs

/-- **No silent change**: a program `Fir.lower` accepts whose roots take their
declared counts passes the step unchanged. -/
theorem closures_of_lower {decl : List Nat} {P : Program} {post : Option PostCert} {cap : Nat} {F : Fir.Program}
    (hl : Fir.lower P = .ok F) (hr : rootsAgree decl P = true) :
    closures decl P post cap = .ok P :=
  closures_of_plain (by simp only [plain, Bool.and_eq_true]; exact ⟨Fir.Proof.lower_ok_firstOrder hl, hr⟩)

/-! ## Root arity preservation through `closures` -/

private theorem shrink_iter_ps (P0 : Program) (p : Shrink.Params) (gd : GDef) :
    ∀ j, (Shrink.Proof.iter P0 p gd j).ps = gd.ps
  | 0 => rfl
  | j + 1 => by
    simp only [Shrink.Proof.iter, Shrink.Proof.roundOr_ps, shrink_iter_ps P0 p gd j]

private theorem postStep_root_arity (prm : Shrink.Params) (s : PostStep) (P Q : Program)
    {cap idx n : Nat} (hw : P.WF) (h : s.run prm P cap = .ok Q)
    (har : ∀ g, P.roots[idx]? = some g → P.arity? g = some n) :
    Q.WF ∧ ∀ g, Q.roots[idx]? = some g → Q.arity? g = some n := by
  cases s with
  | shrink c =>
    simp only [PostStep.run] at h
    split at h
    · obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [checkGlobalNodes_ok hc]
      obtain ⟨hroots, -, -, hQ⟩ := Shrink.Proof.run_global hs
      refine ⟨(Shrink.Proof.run_refines hw hs).1, fun g hr => ?_⟩
      rw [hroots] at hr
      obtain ⟨gd, hg, hn⟩ := Option.map_eq_some_iff.1 (har g hr)
      have hlt := hw.1 g gd hg
      simp only [Program.arity?, hQ g, hlt, ↓reduceIte, hg, Option.map_some, GDef.arity,
        shrink_iter_ps]
      exact congrArg some hn
    · cases h
  | inline r =>
    simp only [PostStep.run] at h
    split at h
    · obtain ⟨⟨P1, f⟩, hround, hc⟩ := Lam.ModesOk.bind_ok h
      rw [checkGlobalNodes_ok hc]
      obtain ⟨hroots, -, -, hQ⟩ := Inline.Proof.round_global hround
      refine ⟨(Inline.Proof.round_refines hw hround).1, fun g hr => ?_⟩
      rw [hroots] at hr
      obtain ⟨gd, hg, hn⟩ := Option.map_eq_some_iff.1 (har g hr)
      have hlt := hw.1 g gd hg
      simp only [Program.arity?, hQ g, hlt, ↓reduceIte, hg, Option.map_some, GDef.arity,
        (Inline.Proof.after_walked g gd).1]
      exact congrArg some hn
    · cases h
  | prune =>
    simp only [PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨(Prune.Proof.run_refines hw).1, fun g' hr' => ?_⟩
    have hroots : (Prune.run P).roots = P.roots.map fun r => (Prune.Proof.renOf P).getD r r := by
      rw [Prune.Proof.run_eq' P]
    rw [hroots, List.getElem?_map, Option.map_eq_some_iff] at hr'
    obtain ⟨g, hrg, rfl⟩ := hr'
    obtain ⟨gd, hg, hn⟩ := Option.map_eq_some_iff.1 (har g hrg)
    have hS := (Prune.Proof.run_seen hw.1).2 g (List.mem_of_getElem? hrg)
    have hglob : (Prune.run P).global? ((Prune.Proof.renOf P).getD g g) =
        some { gd with body := _ } :=
      (Prune.Proof.setting hw.1 hw.2).glob g gd hS hg
    simp only [Program.arity?, hglob, Option.map_some, GDef.arity]
    exact congrArg some hn
  | narrow c =>
    simp only [PostStep.run] at h
    rw [checkReachable_ok h]
    have hN : (Defun.Narrow.run c P).WF ∧
        ∀ g, (Defun.Narrow.run c P).roots[idx]? = some g → (Defun.Narrow.run c P).arity? g = some n := by
      rcases Defun.Narrow.Proof.run_spec (c := c) hw with heq | ⟨-, hw', S, hcl⟩
      · rw [heq]; exact ⟨hw, har⟩
      · refine ⟨hw', fun g hr => ?_⟩
        rw [(Defun.Narrow.Proof.run_tables c P).2.2] at hr
        obtain ⟨gd, hg, hn⟩ := Option.map_eq_some_iff.1 (har g hr)
        have hSg : S g := hcl.roots g (List.mem_of_getElem? hr)
        cases hdk : Walk.isDispatchKey gd.key with
        | false =>
          obtain ⟨gd', -, hQg, hps', -, -⟩ := hcl.nonDisp g gd hg hdk
          simp only [Program.arity?, hQg, Option.map_some, GDef.arity, hps']
          exact congrArg some hn
        | true =>
          obtain ⟨hQg, -⟩ := hcl.disp g gd hSg hg hdk
          simp only [Program.arity?, hQg, Option.map_some, GDef.arity]
          exact congrArg some hn
    obtain ⟨hw1, har1⟩ := hN
    refine ⟨(Prune.Proof.run_refines hw1).1, fun g' hr' => ?_⟩
    have hroots : (Prune.run (Defun.Narrow.run c P)).roots =
        (Defun.Narrow.run c P).roots.map fun r => (Prune.Proof.renOf (Defun.Narrow.run c P)).getD r r := by
      rw [Prune.Proof.run_eq' (Defun.Narrow.run c P)]
    rw [hroots, List.getElem?_map, Option.map_eq_some_iff] at hr'
    obtain ⟨g, hrg, rfl⟩ := hr'
    obtain ⟨gd, hg, hn⟩ := Option.map_eq_some_iff.1 (har1 g hrg)
    have hS := (Prune.Proof.run_seen hw1.1).2 g (List.mem_of_getElem? hrg)
    have hglob : (Prune.run (Defun.Narrow.run c P)).global?
        ((Prune.Proof.renOf (Defun.Narrow.run c P)).getD g g) =
        some { gd with body := _ } :=
      (Prune.Proof.setting hw1.1 hw1.2).glob g gd hS hg
    simp only [Program.arity?, hglob, Option.map_some, GDef.arity]
    exact congrArg some hn
  | deadParam =>
    simp only [PostStep.run] at h
    rw [checkGlobalNodes_ok h]
    rcases DeadParam.Proof.run_spec hw with heq | ⟨hw', -, harEq, -, -⟩
    · rw [heq]; exact ⟨hw, har⟩
    · refine ⟨hw', fun g hr => ?_⟩
      rw [DeadParam.Proof.run_roots P] at hr
      have hp := har g hr
      obtain ⟨gd, hg, -⟩ := Option.map_eq_some_iff.1 hp
      rw [harEq g (hw.1 g gd hg)]
      exact hp

private theorem postSteps_root_arity (prm : Shrink.Params) {cap idx n : Nat} :
    ∀ (steps : List PostStep) (P Q : Program),
      P.WF →
      steps.foldlM (fun Q s => s.run prm Q cap) P = .ok Q →
      (∀ g, P.roots[idx]? = some g → P.arity? g = some n) →
      Q.WF ∧ ∀ g, Q.roots[idx]? = some g → Q.arity? g = some n
  | [], P, Q, hw, h, har => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hw, har⟩
  | s :: rest, P, Q, hw, h, har => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, har1⟩ := postStep_root_arity prm s P P1 hw h1 har
    exact postSteps_root_arity prm rest P1 Q hw1 h2 har1

private theorem runPost_root_arity {pc : PostCert} {P Q : Program} {cap idx n : Nat}
    (hw : P.WF) (h : runPost pc P cap = .ok Q)
    (har : ∀ g, P.roots[idx]? = some g → P.arity? g = some n) :
    ∀ g, Q.roots[idx]? = some g → Q.arity? g = some n := by
  unfold runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [checkGlobalNodes_ok h]
    exact har
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · rw [checkGlobalNodes_ok h2]
      exact (postSteps_root_arity pc.shrink (s :: rest) P P1 hw h1 har).2
    · cases h2

/-- Every root of `closures decl pre post cap = .ok A` has declared arity `some n`
whenever `decl[idx]? = some n` and `A.roots[idx]? = some g`. -/
theorem closures_root_arity? {decl : List Nat} {pre A : Program} {post : Option PostCert} {cap : Nat}
    (hw : pre.WF) (h : closures decl pre post cap = .ok A)
    {idx n : Nat} {g : GlobalId} (hd : decl[idx]? = some n) (hr : A.roots[idx]? = some g) :
    A.arity? g = some n := by
  rcases closures_cases h with ⟨hp, rfl⟩ | ⟨E, Q8, pc, he, h8, hpost⟩
  · simp only [plain, rootsAgree, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    have hzip : (A.roots.zip decl)[idx]? = some (g, n) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨hr, hd⟩
    exact hp.2.2 (g, n) (List.mem_of_getElem? hzip)
  · have hwE := Entry.Proof.run_wf hw he
    have harE : ∀ gE, E.roots[idx]? = some gE → E.arity? gE = some n := by
      intro gE hrE
      obtain ⟨r, n', -, hdn', hcase⟩ := Entry.Proof.run_root he hrE
      rw [hd, Option.some.injEq] at hdn'
      subst hdn'
      rcases hcase with ⟨ha, rfl⟩ | hnew
      · obtain ⟨gd0, hg0, hn⟩ := Option.map_eq_some_iff.1 ha
        simp only [Program.arity?, Entry.Proof.run_global_old hw he hg0, Option.map_some,
          GDef.arity]
        exact congrArg some hn
      · simp only [Program.arity?, hnew, Option.map_some, GDef.arity, Entry.entryDef,
          List.length_replicate]
    have hw8 := (Defun.Proof.step_correct hwE h8).1
    have har8 : ∀ g8, Q8.roots[idx]? = some g8 → Q8.arity? g8 = some n := by
      obtain ⟨X, hXP, hXQ, hX⟩ := Defun.Proof.run_valid hwE.1 (Defun.Proof.defun_run h8)
      subst hXP hXQ
      intro g8 hr8
      rw [hX.roots] at hr8
      obtain ⟨gd, hg, hn⟩ := Option.map_eq_some_iff.1 (harE g8 hr8)
      obtain ⟨gd', hq, hps, -⟩ := hX.old g8 gd hg
      simp only [Program.arity?, hq, Option.map_some, GDef.arity, hps]
      exact congrArg some hn
    exact runPost_root_arity hw8 hpost har8 g hr

/-- Every root of `closures decl pre post cap = .ok A` takes its declared parameter count
from `decl`. -/
theorem closures_root_arity {decl : List Nat} {pre A : Program} {post : Option PostCert} {cap : Nat}
    (hw : pre.WF) (h : closures decl pre post cap = .ok A)
    {idx n : Nat} {g : GlobalId} (hd : decl[idx]? = some n) (hr : A.roots[idx]? = some g) :
    ∀ gd, A.global? g = some gd → gd.ps.length = n := by
  intro gd hg
  have ha := closures_root_arity? hw h hd hr
  simp only [Program.arity?, hg, Option.map_some, GDef.arity, Option.some.injEq] at ha
  exact ha

end IxCC.Anf.Pipeline.Proof
