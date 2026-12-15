import IxCC.Recheck.Proof.LiveClosed
import IxCC.Recheck.Rc.Proof.UnifiedSound

/-! # P1's consumption on the plain-RC route

`soundUnified`'s escape `RcReplay.Front.GoesWrong` narrowed to a `Live` result
(`RcReplay.Front.GoesWrongLive`), as `Recheck.sound_live` narrows `Recheck.sound`'s. The front end
of `runFrontUnified` is `Recheck.front` followed by `Lam.erase`, so the facts the narrowing reads
(L1's `Facts` on the program SrcEval runs and `ShapeOk` from erasure) come from the same lemmas as
on the zero-RC route (`Recheck.front_accepted`, `shapeOk_of_erase`). The narrowing itself is
route-free (`live_of_run`): it reads only the source program, its relevance annotation and the run.

Statements are given with P1's root as a hypothesis (`hrl : RunLiveStmt`), with it proved
(`run_live`: `_closed`), and with `RunSortAgree` discharged by `SortClosed` (`_discharged`) or by
`GradedSortBridge` (`_of_graded`). -/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Obs Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Src.Relevance.Proof.P1

/-- `ShapeOk` of any program erasure accepts (`Erase.Proof.erase_progWF`, `ProgWF.ctorIn`). -/
theorem shapeOk_of_erase {src : Src.Program} {ch : Src.Relevance.Checked} {L : Lam.Program}
    {st : Lam.Erase.Stats} (he : Lam.erase src ch = .ok (L, st)) : ShapeOk src := by
  have hwf := Lam.Erase.Proof.erase_progWF he
  refine ⟨fun c c' sf sf' lv lv' ind j np np' nf nf' ty ty' hc hc' => ?_⟩
  have h1 := hwf.ctorIn (c := c) (sf := sf) (lv := lv) (ind := ind) (cidx := j) (np := np)
    (nf := nf) (ty := ty) hc
  have h2 := hwf.ctorIn (c := c') (sf := sf') (lv := lv') (ind := ind) (cidx := j) (np := np')
    (nf := nf') (ty := ty') hc'
  exact Option.some.inj (h1.symm.trans h2)

/-- L1's facts on the program a successful `Recheck.front` hands on. -/
theorem facts_of_front {cfg : Config} {P : Src.Program} {c : Cert} {src : Src.Program}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    Facts src c.relevance ch := by
  obtain ⟨installed, hchk, hcan, hsrc⟩ := front_accepted h
  subst hsrc
  exact facts_modeEq hchk hcan (Src.Lazify.run_modeEq installed ch.keys)

/-- **The route-free narrowing.** Under L1's facts, `ShapeOk` and the run's sort events, a value
the source run of input `i` returns is `Live`. -/
theorem live_of_run (hrl : RunLiveStmt) {src : Src.Program} {ann : Src.Relevance.Ann}
    {ch : Src.Relevance.Checked} (hf : Facts src ann ch) (hs : ShapeOk src) {i : Nat × List Nat}
    (hsa : ∀ k root, (src.roots[i.1]?).map (·.2) = some root →
      Src.Relevance.Proof.P1.RunSortAgree src ann k root (i.2.map .lit))
    {k : Nat} {v : Lang.Val CheckedProgram}
    (hv : Lang.run (⟨src, ch⟩ : CheckedProgram) i k = .ok v) : Live src ann ch v.2 := by
  change Lam.Erase.Proof.srcRun ⟨src, ch⟩ i k = .ok v at hv
  unfold Lam.Erase.Proof.srcRun at hv
  split at hv
  · rename_i x root hr
    obtain ⟨w, hw, hwv⟩ := bind_ok_inv hv
    cases hwv
    exact hrl hf hs ⟨x, List.mem_of_getElem? hr⟩ (hsa k root (by simp [hr])) hw
  · cases hv

namespace RcReplay

variable {cfg : Config} {P : Src.Program} {c : Cert} {ll : Rt.Rc.Array.ListLayout}
  {f : Front} {a : Artifact}

/-- `Front.GoesWrong` with its value disjunct restricted to a `Live` result: the view rejects a
value with no marker at a read position. -/
def Front.GoesWrongLive (f : Front) (ann : Src.Relevance.Ann) (i : Nat × List Nat) : Prop :=
  ∃ k, (Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) i k).GoesWrong ∨
    ∃ v, Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) i k = .ok v ∧
      Live f.src ann f.checked v.2 ∧ f.view i.1 (Lang.obs v) = none

/-- `SortAgree` for the run of input `i`, at every clock. -/
def Front.RunSortAgree (f : Front) (ann : Src.Relevance.Ann) (i : Nat × List Nat) : Prop :=
  ∀ k root, (f.src.roots[i.1]?).map (·.2) = some root →
    Src.Relevance.Proof.P1.RunSortAgree f.src ann k root (i.2.map .lit)

/-- L1's facts on the program SrcEval runs, under `runFrontUnified`'s acceptance. -/
theorem runFrontUnified_facts (h : runFrontUnified cfg P c ll = .ok f) :
    Facts f.src c.base.relevance f.checked :=
  facts_of_front (runFrontUnified_spec h).1

/-- `ShapeOk` under `runFrontUnified`'s acceptance. -/
theorem runFrontUnified_shapeOk (h : runFrontUnified cfg P c ll = .ok f) : ShapeOk f.src := by
  obtain ⟨st, he⟩ := (runFrontUnified_spec h).2.1
  exact shapeOk_of_erase he

/-- **The narrowing.** Under `runFrontUnified`'s acceptance, the run's sort events and P1's root
(`hrl`), the source goes wrong only by being stuck, trapping, or returning a `Live` value the view
rejects: never because of a marker. -/
theorem Front.goesWrong_live (hrl : RunLiveStmt) (h : runFrontUnified cfg P c ll = .ok f)
    {i : Nat × List Nat} (hsa : f.RunSortAgree c.base.relevance i) :
    f.GoesWrong i → f.GoesWrongLive c.base.relevance i := by
  rintro ⟨k, hgw | ⟨v, hv, hview⟩⟩
  · exact ⟨k, .inl hgw⟩
  · exact ⟨k, .inr ⟨v, hv,
      live_of_run hrl (runFrontUnified_facts h) (runFrontUnified_shapeOk h) hsa hv, hview⟩⟩

/-- **`soundUnified` with the narrowed escape**, under P1's root (`hrl`). -/
theorem sound_live (hrl : RunLiveStmt) (h : runUnified cfg P c ll = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat) (hi : a.front.Covered c i)
    (hsa : a.front.RunSortAgree c.base.relevance i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrongLive c.base.relevance i) ∧
    (¬ a.front.GoesWrongLive c.base.relevance i →
      ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) := by
  have hn := Front.goesWrong_live hrl (runUnified_parts h).1 hsa
  obtain ⟨h1, h2, h3⟩ := soundUnified h D hD i hi
  exact ⟨fun k w hw => (h1 k w hw).imp_right hn, fun hl => h2 (fun hg => hl (hn hg)), h3⟩

/-- **The narrowing**, with P1's root proved (`run_live`). -/
theorem Front.goesWrong_live_closed (h : runFrontUnified cfg P c ll = .ok f) {i : Nat × List Nat}
    (hsa : f.RunSortAgree c.base.relevance i) :
    f.GoesWrong i → f.GoesWrongLive c.base.relevance i :=
  Front.goesWrong_live run_live h hsa

/-- **`soundUnified` with the narrowed escape**, under the run's sort events. -/
theorem sound_live_closed (h : runUnified cfg P c ll = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat) (hi : a.front.Covered c i)
    (hsa : a.front.RunSortAgree c.base.relevance i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrongLive c.base.relevance i) ∧
    (¬ a.front.GoesWrongLive c.base.relevance i →
      ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  sound_live run_live h D hD i hi hsa

private theorem root_mem {f : Front} {i : Nat × List Nat} {root : Src.CId}
    (hr : (f.src.roots[i.1]?).map (·.2) = some root) : ∃ ar, (ar, root) ∈ f.src.roots := by
  simp only [Option.map_eq_some_iff] at hr
  obtain ⟨⟨ar, r'⟩, hget, rfl⟩ := hr
  exact ⟨ar, List.mem_of_getElem? hget⟩

/-- **`SortClosed` discharges `Front.RunSortAgree`** on any `runFrontUnified`-accepted front. -/
theorem Front.runSortAgree_of_sortClosed (h : runFrontUnified cfg P c ll = .ok f)
    (hsc : SortDischarge.SortClosed f.src c.base.relevance f.checked = true) (i : Nat × List Nat) :
    f.RunSortAgree c.base.relevance i := fun _ _ hr =>
  _root_.IxCC.Recheck.runSortAgree_of_sortClosed (runFrontUnified_facts h)
    (runFrontUnified_shapeOk h) hsc (root_mem hr)

/-- **Discharged narrowing** (`Front.RunSortAgree` and `ShapeOk` eliminated) under the
kernel-evaluable static check `SortClosed`. -/
theorem Front.goesWrong_live_discharged (h : runFrontUnified cfg P c ll = .ok f)
    (hsc : SortDischarge.SortClosed f.src c.base.relevance f.checked = true) {i : Nat × List Nat} :
    f.GoesWrong i → f.GoesWrongLive c.base.relevance i :=
  Front.goesWrong_live_closed h (Front.runSortAgree_of_sortClosed h hsc i)

/-- **`soundUnified` with the narrowed escape and `Front.RunSortAgree` discharged.** -/
theorem sound_live_discharged (h : runUnified cfg P c ll = .ok a)
    (hsc : SortDischarge.SortClosed a.front.src c.base.relevance a.front.checked = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat)
    (hi : a.front.Covered c i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrongLive c.base.relevance i) ∧
    (¬ a.front.GoesWrongLive c.base.relevance i →
      ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  sound_live_closed h D hD i hi (Front.runSortAgree_of_sortClosed (runUnified_parts h).1 hsc i)

/-- **`GradedSortBridge` discharges `Front.RunSortAgree`** on any `runFrontUnified`-accepted
front. -/
theorem Front.runSortAgree_of_graded (h : runFrontUnified cfg P c ll = .ok f)
    (hg : GradedSortBridge f.src c.base.relevance f.checked) (i : Nat × List Nat) :
    f.RunSortAgree c.base.relevance i := fun _ _ hr =>
  _root_.IxCC.Recheck.runSortAgree_of_graded (runFrontUnified_facts h)
    (runFrontUnified_shapeOk h) hg (root_mem hr)

/-- **Semantic narrowing** (`GradedSortBridge` from `BinderMeta.pw` and `M.graded`). -/
theorem Front.goesWrong_live_of_graded (h : runFrontUnified cfg P c ll = .ok f)
    (hg : GradedSortBridge f.src c.base.relevance f.checked) {i : Nat × List Nat} :
    f.GoesWrong i → f.GoesWrongLive c.base.relevance i :=
  Front.goesWrong_live_closed h (Front.runSortAgree_of_graded h hg i)

/-- **`soundUnified` with the narrowed escape via `GradedSortBridge`.** -/
theorem sound_live_of_graded (h : runUnified cfg P c ll = .ok a)
    (hg : GradedSortBridge a.front.src c.base.relevance a.front.checked) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat) (hi : a.front.Covered c i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrongLive c.base.relevance i) ∧
    (¬ a.front.GoesWrongLive c.base.relevance i →
      ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  sound_live_closed h D hD i hi (Front.runSortAgree_of_graded (runUnified_parts h).1 hg i)

end RcReplay

end IxCC.Recheck
