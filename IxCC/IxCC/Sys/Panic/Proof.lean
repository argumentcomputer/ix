import IxCC.Sys.Panic.Model

/-!
# Panic-as-Event Semantics Proofs (`IxCC.Sys.Panic.Proof`)

Zero-`sorry`, kernel-pure proofs of the `D-P6a` panic-as-event theorems:
1. **`kernelMeaning_preserved`**: erasing the panic trace under `PanicPolicy.continue`
   recovers the exact pure Lean kernel value `PanicComp.pureEval`.
2. **`abort_stops_at_first_panic` & `abort_bind_ignores_continuation`**: under
   `PanicPolicy.abort`, evaluation halts immediately at the very first panic event with
   exit code `101` (`panicExitCode`) and never executes any subsequent continuation.
3. **`panicFree_policies_agree` & `panicFree_policies_agree_of_abort`**: every panic-free
   computation yields identical outcomes and traces under `.abort` and `.continue`.
4. **`IxCC.Sys.Prog` bridge & confinement (`panicAbortProg_usesOnly`,
   `withPanicAbort_usesOnly`, `withPanicAbort_panicFree_next`,
   `withPanicAbort_firstPanic_next`, `PanicProg.usesOnly_lower`,
   `PanicProg.panicFree_lower_eq`, `PanicProg.lower_ofComp`)**: lowering `PanicPolicy.abort`
   emits `write(stderr, "panic: <msg>\n")` followed unconditionally by `exit_group(101)`
   while preserving `Prog.UsesOnly` seccomp confinement.
-/

set_option autoImplicit false

namespace IxCC.Sys.Panic

open IxCC.Sys

/-! ## Pure Semantics & Policy Equivalence Theorems -/

/-- **Theorem 1 (`kernelMeaning_preserved`)**: evaluating under `PanicPolicy.continue`
always produces `.value (PanicComp.pureEval m)`, preserving the exact pure Lean kernel
meaning of `panicCore`. -/
theorem kernelMeaning_preserved {α : Type} (m : PanicComp α) :
    (PanicComp.eval .continue m).outcome = .value (PanicComp.pureEval m) := by
  induction m with
  | ret _ => rfl
  | panicCore _ _ => rfl
  | bind m k ihm ihk =>
      simp only [PanicComp.eval, PanicComp.pureEval]
      rw [ihm]
      exact ihk (PanicComp.pureEval m)

/-- Under `PanicPolicy.continue`, sequencing concatenates the panic traces of `m` and
`k (pureEval m)`. -/
theorem eval_continue_trace_append {α β : Type} (m : PanicComp α) (k : α → PanicComp β) :
    (PanicComp.eval .continue (.bind m k)).trace =
      (PanicComp.eval .continue m).trace ++
        (PanicComp.eval .continue (k (PanicComp.pureEval m))).trace := by
  simp only [PanicComp.eval, kernelMeaning_preserved m]

/-- If `m` emits no panic events under `.continue`, then `.abort` produces the exact
pure value with an empty trace. -/
theorem eval_abort_of_panicFree {α : Type} (m : PanicComp α)
    (h : (PanicComp.eval .continue m).trace = []) :
    PanicComp.eval .abort m = { outcome := .value (PanicComp.pureEval m), trace := [] } := by
  induction m with
  | ret _ => rfl
  | panicCore _ _ =>
      simp [PanicComp.eval] at h
  | bind m k ihm ihk =>
      rw [eval_continue_trace_append] at h
      have ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
      simp only [PanicComp.eval, PanicComp.pureEval, ihm h1, ihk (PanicComp.pureEval m) h2, List.nil_append]

/-- **Theorem 2 (`abort_stops_at_first_panic`)**: whenever `m` emits at least one panic
event `ev :: rest` under `.continue`, evaluating `m` under `PanicPolicy.abort` halts
immediately with exit code `101` (`panicExitCode`) and singleton witness trace `[ev]`. -/
theorem abort_stops_at_first_panic {α : Type} (m : PanicComp α)
    {ev : PanicEvent} {rest : PanicTrace}
    (h : (PanicComp.eval .continue m).trace = ev :: rest) :
    PanicComp.eval .abort m = { outcome := .aborted panicExitCode ev, trace := [ev] } := by
  induction m generalizing ev rest with
  | ret _ =>
      simp [PanicComp.eval] at h
  | panicCore _ _ =>
      simp only [PanicComp.eval] at h ⊢
      cases h
      rfl
  | bind m k ihm ihk =>
      rw [eval_continue_trace_append] at h
      cases h1 : (PanicComp.eval .continue m).trace with
      | nil =>
          rw [h1, List.nil_append] at h
          have ha1 := eval_abort_of_panicFree m h1
          simp only [PanicComp.eval, ha1, ihk (PanicComp.pureEval m) h, List.nil_append]
      | cons ev₁ rest₁ =>
          rw [h1, List.cons_append] at h
          cases h
          have ha1 := ihm h1
          simp only [PanicComp.eval, ha1]

/-- **Continuation non-execution**: once `m` hits a first panic event under `.abort`,
sequencing `.bind m k` halts at `ev` and is completely independent of `k`. -/
theorem abort_bind_ignores_continuation {α β : Type} (m : PanicComp α)
    (k₁ k₂ : α → PanicComp β) {ev : PanicEvent} {rest : PanicTrace}
    (h : (PanicComp.eval .continue m).trace = ev :: rest) :
    PanicComp.eval .abort (.bind m k₁) = { outcome := .aborted panicExitCode ev, trace := [ev] } ∧
    PanicComp.eval .abort (.bind m k₁) = PanicComp.eval .abort (.bind m k₂) := by
  have hm := abort_stops_at_first_panic m h
  simp [PanicComp.eval, hm]

/-- Under `PanicPolicy.abort`, at most one panic event is ever recorded. -/
theorem eval_abort_trace_length_le_one {α : Type} (m : PanicComp α) :
    (PanicComp.eval .abort m).trace.length ≤ 1 := by
  cases h : (PanicComp.eval .continue m).trace with
  | nil =>
      simp [eval_abort_of_panicFree m h]
  | cons ev rest =>
      simp [abort_stops_at_first_panic m h]

/-- Panic-freeness is invariant between `.continue` and `.abort`. -/
theorem panicFree_iff_abort_trace_nil {α : Type} (m : PanicComp α) :
    (PanicComp.eval .continue m).panicFree ↔ (PanicComp.eval .abort m).panicFree := by
  cases h : (PanicComp.eval .continue m).trace with
  | nil =>
      simp [TracedResult.panicFree, eval_abort_of_panicFree m h, h]
  | cons ev rest =>
      simp [TracedResult.panicFree, abort_stops_at_first_panic m h, h]

/-- **Theorem 3 (`panicFree_policies_agree`)**: any panic-free computation produces
identical `TracedResult` (outcome and trace) under `.abort` and `.continue`. -/
theorem panicFree_policies_agree {α : Type} (m : PanicComp α)
    (h : (PanicComp.eval .continue m).panicFree) :
    PanicComp.eval .abort m = PanicComp.eval .continue m := by
  have ha := eval_abort_of_panicFree m h
  have hc := kernelMeaning_preserved m
  cases hres : PanicComp.eval .continue m with
  | mk out tr =>
      simp only [TracedResult.panicFree, hres] at h
      simp only [hres] at hc
      subst h
      subst hc
      exact ha

/-- Converse direction: if `.abort` finishes with an empty panic trace, it agrees
identically with `.continue`. -/
theorem panicFree_policies_agree_of_abort {α : Type} (m : PanicComp α)
    (h : (PanicComp.eval .abort m).panicFree) :
    PanicComp.eval .abort m = PanicComp.eval .continue m :=
  panicFree_policies_agree m ((panicFree_iff_abort_trace_nil m).mpr h)

/-! ## `IxCC.Sys.Prog` Bridge & Confinement Theorems -/

/-- `Prog.bind` after `Prog.exitGroup` is absorbed because `exit_group` never returns. -/
theorem bind_exitGroup {α β : Type} (status : UInt8) (f : α → Prog β) :
    Prog.bind (Prog.exitGroup status) f = Prog.exitGroup status := by
  simp only [Prog.exitGroup, Prog.bind]
  congr
  funext r
  exact Empty.elim r

/-- `Prog.bind` after `panicAbortProg` is absorbed: no continuation can run after an abort. -/
theorem bind_panicAbortProg {α β : Type} (ev : PanicEvent) (f : α → Prog β) :
    Prog.bind (panicAbortProg ev) f = panicAbortProg ev := by
  simp only [panicAbortProg, Prog.bind_assoc, bind_exitGroup]

/-- `panicAbortProg` uses only `.write` and `.exitGroup` syscalls. -/
theorem panicAbortProg_usesOnly {α : Type} (ev : PanicEvent)
    {allowed : OpTag → Prop} (hw : allowed .write) (he : allowed .exitGroup) :
    Prog.UsesOnly allowed (panicAbortProg (α := α) ev) :=
  Prog.UsesOnly.bind (Prog.UsesOnly.callOp hw) (fun _ => Prog.UsesOnly.exitGroup panicExitCode he)

/-- First observable syscall of `panicAbortProg ev` is `write(stderr, "panic: <msg>\n")`. -/
theorem panicAbortProg_next_write (ev : PanicEvent) :
    Prog.next (panicAbortProg ev) [] = .request (.write Fd.stderr (panicStderrBytes ev)) := rfl

/-- Second observable syscall of `panicAbortProg ev` is unconditionally `exit_group(101)`,
for any valid `write` answer (including partial writes or `EPIPE`). -/
theorem panicAbortProg_next_exit (ev : PanicEvent) (ans : Answer)
    {r : Except Errno Nat}
    (hdec : Answer.decode (.write Fd.stderr (panicStderrBytes ev)) ans = some r) :
    Prog.next (panicAbortProg ev) [ans] = .request (.exitGroup panicExitCode) := by
  simp [panicAbortProg, Prog.write, Prog.callOp, Prog.bind, Prog.next, Prog.head, hdec, Prog.exitGroup]

/-- Concrete specialization: `write` succeeds with `n ≤ (panicStderrBytes ev).size` bytes written. -/
theorem panicAbortProg_next_exit_after_writeOk (ev : PanicEvent) (n : Nat)
    (hn : n ≤ (panicStderrBytes ev).size) :
    Prog.next (panicAbortProg ev) [.writeOk n] = .request (.exitGroup panicExitCode) := by
  apply panicAbortProg_next_exit ev (.writeOk n) (r := .ok n)
  simp [Answer.decode, hn]
  rfl

/-- Concrete specialization: `write` fails with `errno` (e.g. `EPIPE`). -/
theorem panicAbortProg_next_exit_after_err (ev : PanicEvent) (e : Errno) :
    Prog.next (panicAbortProg ev) [.err e] = .request (.exitGroup panicExitCode) := rfl

/-- `withPanicAbort` preserves `Prog.UsesOnly` whenever `allowed` admits `.write`,
`.exitGroup`, and every continuation `k a`. -/
theorem withPanicAbort_usesOnly {α : Type} (r : TracedResult α) (k : α → Prog Unit)
    {allowed : OpTag → Prop}
    (hw : allowed .write) (he : allowed .exitGroup)
    (hk : ∀ a, Prog.UsesOnly allowed (k a)) :
    Prog.UsesOnly allowed (withPanicAbort r k) := by
  unfold withPanicAbort
  cases r.outcome with
  | value v => exact hk v
  | aborted _ ev => exact panicAbortProg_usesOnly ev hw he

/-- For a panic-free `m`, `runPanicInProg .abort m k` has the exact same `Prog.next`
trace as running `k (PanicComp.pureEval m)` directly. -/
theorem withPanicAbort_panicFree_next {α : Type} (m : PanicComp α) (k : α → Prog Unit)
    (h : (PanicComp.eval .continue m).panicFree) (answers : List Answer) :
    Prog.next (runPanicInProg .abort m k) answers =
      Prog.next (k (PanicComp.pureEval m)) answers := by
  simp [runPanicInProg, withPanicAbort, eval_abort_of_panicFree m h]

/-- For a panic-free `m`, `runPanicInProg` under `.abort` and `.continue` produce
bit-identical `Prog.next` traces for every platform answer sequence. -/
theorem runPanicInProg_panicFree_agree {α : Type} (m : PanicComp α) (k : α → Prog Unit)
    (h : (PanicComp.eval .continue m).panicFree) (answers : List Answer) :
    Prog.next (runPanicInProg .abort m k) answers =
      Prog.next (runPanicInProg .continue m k) answers := by
  rw [runPanicInProg, runPanicInProg, panicFree_policies_agree m h]

/-- When `m` panics with first event `ev`, `runPanicInProg .abort m k` emits
`write(stderr, panicStderrBytes ev)` followed by `exit_group(101)` and never enters `k`. -/
theorem withPanicAbort_firstPanic_next {α : Type} (m : PanicComp α) (k : α → Prog Unit)
    {ev : PanicEvent} {rest : PanicTrace}
    (h : (PanicComp.eval .continue m).trace = ev :: rest) :
    Prog.next (runPanicInProg .abort m k) [] =
      .request (.write Fd.stderr (panicStderrBytes ev)) ∧
    ∀ ans (r : Except Errno Nat),
      Answer.decode (.write Fd.stderr (panicStderrBytes ev)) ans = some r →
      Prog.next (runPanicInProg .abort m k) [ans] = .request (.exitGroup panicExitCode) := by
  have ha := abort_stops_at_first_panic m h
  simp only [runPanicInProg, withPanicAbort, ha]
  exact ⟨rfl, fun ans _ hdec => panicAbortProg_next_exit ev ans hdec⟩

/-! ## `PanicProg` Lowering, Homomorphism & Confinement Theorems -/

/-- `PanicProg.lower` preserves `Prog.UsesOnly` seccomp confinement under both policies. -/
theorem PanicProg.usesOnly_lower {α : Type} {allowed : OpTag → Prop}
    (policy : PanicPolicy) (hw : allowed .write) (he : allowed .exitGroup) :
    ∀ {p : PanicProg α}, PanicProg.UsesOnly allowed p →
      Prog.UsesOnly allowed (PanicProg.lower policy p)
  | .ret _, _ => trivial
  | .call _ _, h => ⟨h.1, fun r => PanicProg.usesOnly_lower policy hw he (h.2 r)⟩
  | .panicCore msg d k, h => by
      cases policy with
      | «continue» => exact PanicProg.usesOnly_lower (p := k d) .continue hw he (h d)
      | abort => exact panicAbortProg_usesOnly ⟨msg⟩ hw he

/-- End-to-end Tier2 seccomp confinement for `PanicProg.lower`: every syscall requested
by `Prog.next (PanicProg.lower policy p) answers` lies in `allowed`. -/
theorem PanicProg.next_usesOnly_lower {allowed : OpTag → Prop}
    (policy : PanicPolicy) (hw : allowed .write) (he : allowed .exitGroup)
    {p : PanicProg Unit} (hu : PanicProg.UsesOnly allowed p)
    (answers : List Answer) {op : Op}
    (hreq : Prog.next (PanicProg.lower policy p) answers = .request op) :
    allowed op.tag :=
  Prog.next_usesOnly (PanicProg.usesOnly_lower policy hw he hu) answers hreq

/-- `PanicProg.lower` is a monad homomorphism for `PanicProg.bind` under both policies. -/
theorem PanicProg.lower_bind {α β : Type} (policy : PanicPolicy) :
    ∀ (p : PanicProg α) (f : α → PanicProg β),
      PanicProg.lower policy (PanicProg.bind p f) =
        Prog.bind (PanicProg.lower policy p) (fun a => PanicProg.lower policy (f a))
  | .ret _, _ => rfl
  | .call op k, f => by
      simp only [PanicProg.bind, PanicProg.lower, Prog.bind]
      congr
      funext r
      exact PanicProg.lower_bind policy (k r) f
  | .panicCore msg d k, f => by
      cases policy with
      | «continue» =>
          simp only [PanicProg.bind, PanicProg.lower]
          exact PanicProg.lower_bind .continue (k d) f
      | abort =>
          simp only [PanicProg.bind, PanicProg.lower, bind_panicAbortProg]

/-- Exact bridge between `PanicComp.eval` and `PanicProg.lower ∘ PanicProg.ofComp` under
both `.abort` and `.continue`. -/
theorem PanicProg.lower_ofComp {α : Type} (policy : PanicPolicy) (m : PanicComp α) :
    PanicProg.lower policy (PanicProg.ofComp m) =
      match (PanicComp.eval policy m).outcome with
      | .value v => .ret v
      | .aborted _ ev => panicAbortProg ev := by
  induction m with
  | ret _ => rfl
  | panicCore msg d =>
      cases policy <;> rfl
  | bind m k ihm ihk =>
      simp only [PanicProg.ofComp, PanicProg.lower_bind, ihm, PanicComp.eval]
      cases h : (PanicComp.eval policy m).outcome with
      | value v =>
          simpa [Prog.bind] using ihk v
      | aborted code ev =>
          simp [bind_panicAbortProg]

/-- For a panic-free `PanicProg`, `.abort` and `.continue` lower to the exact same `Prog`. -/
theorem PanicProg.panicFree_lower_eq {α : Type} :
    ∀ {p : PanicProg α}, PanicProg.PanicFree p →
      PanicProg.lower .abort p = PanicProg.lower .continue p
  | .ret _, _ => rfl
  | .call _ k, h => by
      simp only [PanicProg.lower]
      congr
      funext r
      exact PanicProg.panicFree_lower_eq (h r)
  | .panicCore _ _ _, h => False.elim h

/-- For a panic-free `PanicProg Unit`, `.abort` and `.continue` produce identical
`Prog.next` observable traces for every answer list. -/
theorem PanicProg.panicFree_lower_next_eq {p : PanicProg Unit}
    (hp : PanicProg.PanicFree p) (answers : List Answer) :
    Prog.next (PanicProg.lower .abort p) answers =
      Prog.next (PanicProg.lower .continue p) answers := by
  rw [PanicProg.panicFree_lower_eq hp]

/-- Reaching a `panicCore` node in `PanicProg` under `.abort` emits
`write(stderr, "panic: <msg>\n")` then `exit_group(101)`, ignoring continuation `k`. -/
theorem PanicProg.abort_panic_next {α : Type} (msg : String) (d : α) (k : α → PanicProg Unit) :
    Prog.next (PanicProg.lower .abort (.panicCore msg d k)) [] =
      .request (.write Fd.stderr (panicStderrBytes ⟨msg⟩)) ∧
    ∀ ans (r : Except Errno Nat),
      Answer.decode (.write Fd.stderr (panicStderrBytes ⟨msg⟩)) ans = some r →
      Prog.next (PanicProg.lower .abort (.panicCore msg d k)) [ans] =
        .request (.exitGroup panicExitCode) :=
  ⟨rfl, fun ans _ hdec => panicAbortProg_next_exit ⟨msg⟩ ans hdec⟩

end IxCC.Sys.Panic
